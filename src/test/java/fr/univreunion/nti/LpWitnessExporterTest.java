/*
 * Copyright 2026 Etienne Payet <etienne.payet at univ-reunion.fr>
 *
 * This file is part of NTI.
 *
 * NTI is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 *
 * NTI is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with NTI. If not, see <https://www.gnu.org/licenses/>.
 */

package fr.univreunion.nti;

import static org.junit.jupiter.api.Assertions.*;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.PrintWriter;
import java.io.StringReader;
import java.io.StringWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import fr.univreunion.nti.parse.lp.ParserLp;
import fr.univreunion.nti.parse.lp.ScannerLp;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.ModeNonTerminationTracker;
import fr.univreunion.nti.program.lp.binaryunfolding.LpBinaryNonTerminationProver;
import fr.univreunion.nti.program.lp.patternunfolding.LpPatternNonTerminationProver;

/**
 * Exercises LP parsing, binary proof search and the command-line JSON writer.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class LpWitnessExporterTest {
	/** Temporary destination for exported JSON files. */
	@TempDir Path directory;

	/**
	 * Preserves the earlier parameterized guard witness and proof diagnostics
	 * at every verbosity level.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesParameterizedGuardBlocksAtEveryVerbosity() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = benchmark("emmes-nonloop-ex1_1");
			Proof proof = provePattern(lp, verbosity);
			String before = proof.toString();
			Path output = this.directory.resolve("parameterized-" + verbosity + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals("""
					{
					  "format_version": 1,
					  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
					  "selection_strategy": "leftmost",
					  "start": "f(s(0),0)",
					  "stem": [],
					  "loop": [["(r1,1)"], ["(r3,1)"], ["(r2,1)", "(r5,1)", "(r4,1)"]],
					  "loop_prefix": "root"
					}
					""", Files.readString(output));
			assertTrue(log.toString().contains("JSON witness written"));
			assertEquals(before, proof.toString());
		}
	}

	/**
	 * Writes the newly certified diagonal with all original arithmetic clauses,
	 * preserving diagnostics and the claimed query at every verbosity.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesDiagonalGuardAndArithmeticBlocksAtEveryVerbosity() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = benchmark("emmes-nonloop-ex1_2");
			Proof proof = provePattern(lp, verbosity);
			String before = proof.toString();
			Path output = this.directory.resolve("diagonal-" + verbosity + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals("""
					{
					  "format_version": 1,
					  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
					  "selection_strategy": "leftmost",
					  "start": "f(s(0),0)",
					  "stem": [],
					  "loop": [["(r1,1)"], ["(r3,1)"], ["(r2,1)", "(r5,1)"], ["(r7,1)"], ["(r6,1)", "(r4,1)"], ["(r7,1)"], ["(r6,1)"]],
					  "loop_prefix": "root"
					}
					""", Files.readString(output));
			assertTrue(log.toString().contains("JSON witness written"));
			assertEquals(before, proof.toString());
		}
	}

	/**
	 * Keeps a proof requiring independently evolving parameters unavailable when
	 * its common-index diagonal has no supported continuation certificate.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void leavesUnsupportedParameterizedProofWithoutFile() throws IOException {
		Lp lp = benchmark("emmes-nonloop-ex2_1");
		Proof proof = provePattern(lp, Verbosity.QUIET);
		String before = proof.toString();
		Path output = this.directory.resolve("unsupported-parameterized.json");
		StringWriter log = new StringWriter();
		WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
		assertFalse(Files.exists(output));
		assertTrue(log.toString().contains("JSON witness unavailable"));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		assertEquals(before, proof.toString());
	}

	/**
	 * Loads an exact LP benchmark fixture including its query declaration.
	 *
	 * @param name the fixture name without its extension
	 * @return the parsed input
	 * @throws IOException if reading or parsing fails
	 */
	private static Lp benchmark(String name) throws IOException {
		try (var stream = LpWitnessExporterTest.class.getResourceAsStream("/lp-parametric-witness/" + name + ".pl")) {
			assertNotNull(stream, name);
			return parse(new String(stream.readAllBytes(), StandardCharsets.UTF_8));
		}
	}

	/**
	 * Runs the pattern prover directly to make witness selection deterministic.
	 *
	 * @param lp the original input program
	 * @param verbosity the requested proof verbosity
	 * @return the nontermination proof
	 */
	private static Proof provePattern(Lp lp, Verbosity verbosity) {
		Proof proof = new LpPatternNonTerminationProver(lp).prove(new AnalysisContext(verbosity, null, true),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		return proof;
	}

	/**
	 * Ground growth and nonground list descent export identically at all
	 * verbosity levels, using the original clause number.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesUnitLoopWitnessesAtEveryVerbosity() throws IOException {
		List<String> inputs = List.of(
				"%query: p(i).\nunused(a).\np(X) :- p(s(X)).",
				"%query: p(o).\nunused(a).\np([X|Xs]) :- p(Xs).");
		List<String> starts = List.of("p(a)", "p([_0|_1])");
		for (int i = 0; i < inputs.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(inputs.get(i));
				Proof proof = prove(lp, verbosity);
				String before = proof.toString();
				Path output = this.directory.resolve(i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				String expected = """
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "%s",
						  "stem": [],
						  "loop": [["(r2,1)"]],
						  "loop_prefix": "root"
						}
						""".formatted(starts.get(i));
				assertEquals(expected, Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * A derived unit loop writes all original SLD steps as one block at every
	 * verbosity, without changing the winning proof or its textual output.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesComposedUnitLoopWitnessesAtEveryVerbosity() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = parse("%query: p(i).\nunused(a).\np(X) :- q(X).\nq(X) :- p(s(X)).");
			Proof proof = prove(lp, verbosity);
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			Path output = this.directory.resolve("composed-" + verbosity + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals("""
					{
					  "format_version": 1,
					  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
					  "selection_strategy": "leftmost",
					  "start": "p(a)",
					  "stem": [],
					  "loop": [["(r2,1)", "(r3,1)"]],
					  "loop_prefix": "root"
					}
					""", Files.readString(output));
			assertTrue(log.toString().contains("JSON witness written"));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			assertEquals(before, proof.toString());
		}
	}

	/**
	 * Extended pairs write a finite stem and a separate terminal loop, including
	 * nonground entries and prefixes containing several original clauses.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesExtendedLoopingPairsAtEveryVerbosity() throws IOException {
		List<String> inputs = List.of(
				"%query: p(i).\nunused(a).\np(X) :- q(X).\nq(X) :- q(s(X)).",
				"%query: p(o).\nunused(a).\np(X) :- q(X).\nq([H|T]) :- q(T).",
				"%query: p(i).\nunused(a).\np(X) :- q(X).\nq(X) :- r(X).\nr(X) :- r(s(X)).");
		List<String> starts = List.of("p(a)", "p(_0)", "p(a)");
		List<String> stems = List.of("\"(r2,1)\"", "\"(r2,1)\"", "\"(r2,1)\", \"(r3,1)\"");
		List<Integer> loops = List.of(3, 3, 4);
		for (int i = 0; i < inputs.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(inputs.get(i));
				Proof proof = prove(lp, verbosity);
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				Path output = this.directory.resolve("extended-" + i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "%s",
						  "stem": [%s],
						  "loop": [["(r%d,1)"]],
						  "loop_prefix": "root"
						}
						""".formatted(starts.get(i), stems.get(i), loops.get(i)), Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * Prefix facts are emitted as original leftmost actions at every verbosity.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesOriginalFactPrefixWitnessesAtEveryVerbosity() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = parse("%query: p(i).\np(X) :- ok(X), p(s(X)).\nok(X).");
			Proof proof = prove(lp, verbosity);
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			Path output = this.directory.resolve("fact-prefix-" + verbosity + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals("""
					{
					  "format_version": 1,
					  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
					  "selection_strategy": "leftmost",
					  "start": "p(a)",
					  "stem": [],
					  "loop": [["(r1,1)", "(r2,1)"]],
					  "loop_prefix": "root"
					}
					""", Files.readString(output));
			assertTrue(log.toString().contains("JSON witness written"));
			assertEquals(before, proof.toString());
		}
	}

	/**
	 * Derived facts expand to original actions in both loops and finite stems.
	 * Fact scope markers are internal and never appear in JSON.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesDerivedFactPrefixesAtEveryVerbosity() throws IOException {
		List<String> inputs = List.of(
				"%query: p(i).\np(X) :- ok(X), p(s(X)).\nok(X) :- base(X).\nbase(X).",
				"%query: p(i).\np(X) :- ok(X), q(X).\nok(X) :- base(X).\nbase(X).\nq(X) :- q(s(X)).");
		List<String> stems = List.of("", "\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"");
		List<String> loops = List.of("\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"", "\"(r4,1)\"");
		for (int i = 0; i < inputs.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(inputs.get(i));
				Proof proof = prove(lp, verbosity);
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				Path output = this.directory.resolve("derived-fact-" + i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "p(a)",
						  "stem": [%s],
						  "loop": [[%s]],
						  "loop_prefix": "root"
						}
						""".formatted(stems.get(i), loops.get(i)), Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * First projections export original actions in loops and stems; their pending
	 * suffixes require no new JSON field and do not affect proof diagnostics.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesFirstProjectionWitnessesAtEveryVerbosity() throws IOException {
		List<String> inputs = List.of(
				"%query: p(i).\np(X) :- p(s(X)), q(X).",
				"%query: p(i).\np(X) :- q(X), waiting(X).\nq(X) :- q(s(X)), saved(X).",
				"%query: p(i).\np(X) :- q(X), waiting(X).\nq(X) :- p(s(X)), saved(X).");
		List<String> stems = List.of("", "\"(r1,1)\"", "");
		List<String> loops = List.of("\"(r1,1)\"", "\"(r2,1)\"", "\"(r1,1)\", \"(r2,1)\"");
		for (int i = 0; i < inputs.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(inputs.get(i));
				Proof proof = prove(lp, verbosity);
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				Path output = this.directory.resolve("first-projection-" + i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "p(a)",
						  "stem": [%s],
						  "loop": [[%s]],
						  "loop_prefix": "root"
						}
						""".formatted(stems.get(i), loops.get(i)), Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * Combined prefixes and suffixes export at every verbosity, with original
	 * or derived facts, both in a repeating loop and in a finite stem.
	 *
	 * @throws IOException if parsing or output access fails
	 */
	@Test
	void writesCombinedPrefixAndSuffixAtEveryVerbosity() throws IOException {
		List<String> inputs = List.of(
				"%query: p(i).\np(X) :- ok(X), p(s(X)), q(X).\nok(X).",
				"%query: p(i).\np(X) :- ok(X), p(s(X)), q(X).\nok(X) :- base(X).\nbase(X).",
				"%query: p(i).\np(X) :- ok(X), q(X), waiting(X).\nok(X) :- base(X).\nbase(X).\nq(X) :- q(s(X)).");
		List<String> stems = List.of("", "", "\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"");
		List<String> loops = List.of("\"(r1,1)\", \"(r2,1)\"", "\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"", "\"(r4,1)\"");
		for (int i = 0; i < inputs.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(inputs.get(i));
				Proof proof = prove(lp, verbosity);
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				Path output = this.directory.resolve("prefix-suffix-" + i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "p(a)",
						  "stem": [%s],
						  "loop": [[%s]],
						  "loop_prefix": "root"
						}
						""".formatted(stems.get(i), loops.get(i)), Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * Exercises JSON writing for both proof families without a prover race.
	 *
	 * @throws IOException if parsing or writing fails
	 */
	@Test
	void writesPatternAndRecurrentWitnesses() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp patternLp = parse("%query: p(i).\np(X) :- p(s(X)).");
			Proof patternProof = new fr.univreunion.nti.program.lp.patternunfolding.LpPatternNonTerminationProver(patternLp)
					.prove(new AnalysisContext(verbosity, null, true), new ModeNonTerminationTracker(patternLp.getMode())).getProof();
			Lp recurrentLp = parse("%query: p(i,i).\np(X,s(Y)) :- p(X,Y).\np(X,0) :- p(s(X),s(X)).");
			Proof recurrentProof = prove(recurrentLp, verbosity);
			assertTrue(recurrentProof.toString().contains("recurrent pair"));
			List<Proof> proofs = List.of(patternProof, recurrentProof);
			List<Lp> programs = List.of(patternLp, recurrentLp);
			List<String> starts = List.of("p(0)", "p(0,0)");
			List<String> loops = List.of("[[\"(r1,1)\"]]", "[[\"(r2,1)\"], [\"(r1,1)\"]]");
			for (int i = 0; i < proofs.size(); i++) {
				Proof proof = proofs.get(i);
				String before = proof.toString();
				Path output = this.directory.resolve("new-family-" + i + "-" + verbosity + ".json");
				WitnessExporter.export(proof, programs.get(i), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter()));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "%s",
						  "stem": [],
						  "loop": %s,
						  "loop_prefix": "root"
						}
						""".formatted(starts.get(i), loops.get(i)), Files.readString(output));
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * The pattern engine exports first-atom projections without a race against
	 * binary unfolding, including finite derived prefix facts.
	 *
	 * @throws IOException if parsing or writing fails
	 */
	@Test
	void writesPatternFirstProjectionsAndDerivedPatternPrefixes() throws IOException {
		List<String> sources = List.of("%query: p(i).\np(X) :- p(s(X)), q(X).",
				"%query: p(i).\np(X) :- ok(X), p(s(X)), q(X).\nok(X) :- base(X).\nbase(X).",
				"%query: p(i).\np(X) :- ok(X), p(s(X)).\nok(X) :- base(X).\nbase(X).",
				"%query: p(i).\np(X) :- ok(X), p(s(X)), q(X).\nok(X) :- mid(X), base(X).\nmid(X) :- base(X).\nbase(X).");
		List<String> loops = List.of("\"(r1,1)\"", "\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"",
				"\"(r1,1)\", \"(r2,1)\", \"(r3,1)\"",
				"\"(r1,1)\", \"(r2,1)\", \"(r3,1)\", \"(r4,1)\", \"(r4,1)\"");
		for (int i = 0; i < sources.size(); i++) {
			for (Verbosity verbosity : Verbosity.values()) {
				Lp lp = parse(sources.get(i));
				Proof proof = new fr.univreunion.nti.program.lp.patternunfolding.LpPatternNonTerminationProver(lp)
						.prove(new AnalysisContext(verbosity, null, true), new ModeNonTerminationTracker(lp.getMode())).getProof();
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				Path output = this.directory.resolve("pattern-suffix-" + i + "-" + verbosity + ".json");
				StringWriter log = new StringWriter();
				WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
				assertEquals("""
						{
						  "format_version": 1,
						  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
						  "selection_strategy": "leftmost",
						  "start": "p(0)",
						  "stem": [],
						  "loop": [[%s]],
						  "loop_prefix": "root"
						}
						""".formatted(loops.get(i)), Files.readString(output));
				assertTrue(log.toString().contains("JSON witness written"));
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * Original prefix facts appear as ordinary JSON actions at every verbosity.
	 *
	 * @throws IOException if parsing or writing fails
	 */
	@Test
	void writesPatternOriginalFactPrefixes() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = parse("%query: p(i).\np(X) :- ok(X), p(s(X)), q(X).\nok(X).");
			Proof proof = new fr.univreunion.nti.program.lp.patternunfolding.LpPatternNonTerminationProver(lp)
					.prove(new AnalysisContext(verbosity, null, true), new ModeNonTerminationTracker(lp.getMode())).getProof();
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			Path output = this.directory.resolve("pattern-original-fact-" + verbosity + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, lp, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals("""
					{
					  "format_version": 1,
					  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
					  "selection_strategy": "leftmost",
					  "start": "p(0)",
					  "stem": [],
					  "loop": [["(r1,1)", "(r2,1)"]],
					  "loop_prefix": "root"
					}
					""", Files.readString(output));
			assertTrue(log.toString().contains("JSON witness written"));
			assertEquals(before, proof.toString());
		}
	}

	/**
	 * Parses a complete LP input, including its query declaration.
	 *
	 * @param source the program text
	 * @return the parsed input
	 * @throws IOException if parsing fails
	 */
	private static Lp parse(String source) throws IOException {
		return (Lp) new ParserLp("unit.pl", new ScannerLp(
				new BufferedReader(new StringReader(source)))).parse();
	}

	/**
	 * Runs the binary prover directly so competing techniques do not make
	 * the exporter test depend on thread scheduling.
	 *
	 * @param lp the input program
	 * @param verbosity the proof verbosity
	 * @return the binary prover's result
	 */
	private static Proof prove(Lp lp, Verbosity verbosity) {
		return new LpBinaryNonTerminationProver(lp).prove(
				new AnalysisContext(verbosity, null, true),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
	}

	/**
	 * Creates the writer used for export diagnostics.
	 *
	 * @param output the destination for diagnostics
	 * @return a printer borrowing that destination
	 */
	private static Printer printer(StringWriter output) {
		return new Printer(new PrintWriter(output, true), true, false);
	}
}
