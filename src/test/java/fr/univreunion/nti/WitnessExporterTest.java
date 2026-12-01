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

import java.io.IOException;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.HashMap;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.program.trs.patternunfolding.PatternRuleTrsProvenance;
import fr.univreunion.nti.program.pattern.UnaryLinearCertificate;
import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.argument.ArgumentIclp25;
import fr.univreunion.nti.program.trs.patternunfolding.PatternRuleTrs;
import fr.univreunion.nti.program.trs.patternunfolding.patternproducer.CorrectPatternRuleTrsProducer;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.program.trs.prooftech.TechRegularLanguageNonTermination;
import fr.univreunion.nti.program.trs.prooftech.TechRootVariantCycle;

/**
 * Tests command-line witness export and destination handling.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class WitnessExporterTest {
	@TempDir Path directory;

	/**
	 * Exports an actual EEG proof using two-parameter weakening at every CLI
	 * verbosity, and keeps an unsupported coupled-counter proof without a file.
	 *
	 * @throws IOException if fixture or output access fails
	 */
	@Test
	void cliExportsEegDiagonalAtEveryVerbosity() throws IOException {
		for (String example : List.of("ex1_2", "ex2_1")) {
			Path input = this.directory.resolve(example + ".ari");
			try (var stream = WitnessExporterTest.class.getResourceAsStream(
					"/trs-eeg-witness/emmes-nonloop-" + example + ".ari")) {
				assertNotNull(stream);
				Files.copy(stream, input);
			}
			for (String verbosity : List.of("-prove", "-v", "-vv")) {
				Path output = this.directory.resolve(example + verbosity + ".json");
				StringWriter log = new StringWriter();
				new NtiRunner().analyze(Options.parse(new String[] {
						input.toString(), verbosity, "-witness-json=" + output }), printer(log));
				assertTrue(log.toString().startsWith("NO"));
				if (example.equals("ex2_1")) {
					assertFalse(Files.exists(output));
					assertTrue(log.toString().contains("JSON witness unavailable"));
				} else {
					assertEquals("""
							{
							  "format_version": 1,
							  "input_sha256": "c7106ecf866bc912bc218597197d2997afbffca59af0e78d785b1a4a8d51e430",
							  "rewriting_strategy": "no_strategy",
							  "start": "f(true,s(s(s(|0|))),s(|0|))",
							  "stem": [],
							  "loop": [["(r1,any)"], ["(r4,any)"], ["(r2,any)"], ["(r6,any)"], ["(r8,any)"], ["(r7,any)"], ["(r5,any)"], ["(r8,any)"], ["(r7,any)"]],
							  "loop_prefix": "root"
							}
							""", Files.readString(output));
				}
			}
		}
	}

	/**
	 * Exports a composed double-context-shift proof through the CLI's writer,
	 * including both repeated blocks and input numbering after rule copies.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writesTwoContextShiftsPatternWitness() throws IOException {
		ParserString parser = new ParserString();
		RuleTrs entryRule = parser.parseTrsRule("h(X) -> box(p(X,X),X)", new HashMap<>());
		RuleTrs closing = parser.parseTrsRule("p(0,0) -> done", new HashMap<>());
		RuleTrs first = parser.parseTrsRule("p(s(X),Y) -> p(X,Y)", new HashMap<>());
		RuleTrs second = parser.parseTrsRule("p(X,s(Y)) -> p(X,Y)", new HashMap<>());
		RuleTrs returning = parser.parseTrsRule("box(done,X) -> h(s(X))", new HashMap<>());
		Trs original = new Trs("two-context-shifts", List.of(entryRule, closing, first, second, returning), "FULL");
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(entryRule.deepCopy());
		PatternRuleTrs macro = CorrectPatternRuleTrsProducer.tryBuildPatternRuleFromTwoContextShifts(
				closing.deepCopy(), first.deepCopy(), second.deepCopy());
		assertNotNull(macro);
		PatternRuleTrs middle = entry.unfoldForwardsWith(macro, new Position(0), entry.getRight().get(new Position(0)), 1);
		assertNotNull(middle);
		PatternRuleTrs pattern = middle.unfoldForwardsWith(CorrectPatternRuleTrsProducer.buildTrivialPatternRule(
				returning.deepCopy()), new Position(), middle.getRight(), 2);
		assertNotNull(pattern);
		String expected = null;
		for (boolean verbose : List.of(false, true)) {
			Proof proof = new Proof(verbose);
			proof.setResult(Proof.ProofResult.NO);
			proof.setArgument(new ArgumentIclp25(pattern));
			String before = proof.toString();
			Path output = this.directory.resolve("two-context-shifts-" + verbose + ".json");
			WitnessExporter.export(proof, original, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter()));
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"h(s(0))\""), json);
			assertTrue(json.contains("\"loop\": [[\"(r1,any)\"], [\"(r3,any)\"], [\"(r4,any)\"], [\"(r2,any)\"], [\"(r5,any)\"]]"), json);
			assertEquals(before, proof.toString());
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Writes an actual composed ternary context-shift proof through the CLI's
	 * writer, preserving input numbering across TRS copies and verbosity modes.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writesContextShiftPatternWitness() throws IOException {
		ParserString parser = new ParserString();
		RuleTrs entryRule = parser.parseTrsRule("h(X) -> box(p(X,0,X))", new HashMap<>());
		RuleTrs closing = parser.parseTrsRule("box(p(0,A,A)) -> h(s(A))", new HashMap<>());
		RuleTrs shifting = parser.parseTrsRule("p(s(X),Y,Z) -> p(X,s(Y),Z)", new HashMap<>());
		Trs original = new Trs("context-shift", List.of(entryRule, closing, shifting), "FULL");
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(entryRule.deepCopy());
		PatternRuleTrs macro = CorrectPatternRuleTrsProducer.collectPatternRulesFromContextShift(
				closing.deepCopy(), shifting.deepCopy()).iterator().next();
		PatternRuleTrs pattern = entry.unfoldForwardsWith(macro, new Position(), entry.getRight(), 1);
		assertNotNull(pattern);
		String expected = null;
		for (boolean verbose : List.of(false, true)) {
			Proof proof = new Proof(verbose);
			proof.setResult(Proof.ProofResult.NO);
			proof.setArgument(new ArgumentIclp25(pattern));
			String before = proof.toString();
			Path output = this.directory.resolve("context-shift-" + verbose + ".json");
			WitnessExporter.export(proof, original, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter()));
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"h(s(0))\""), json);
			assertTrue(json.contains("\"loop\": [[\"(r1,any)\"], [\"(r3,any)\"], [\"(r2,any)\"]]"), json);
			assertEquals(before, proof.toString());
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Regresses the copied-rule identity failure in the complete CLI pipeline
	 * on TRS_Standard/EEG_IJCAR_12/emmes-nonloop-ex1_1.ari.
	 *
	 * @throws IOException if input or output access fails
	 */
	@Test
	void cliExportsEmmesPatternWitnessFromCopiedTrs() throws IOException {
		Path input = this.directory.resolve("emmes-nonloop-ex1_1.ari");
		try (var resource = getClass().getResourceAsStream("/examples/EEG_IJCAR_12/emmes-nonloop-ex1_1.ari")) {
			assertNotNull(resource);
			Files.copy(resource, input);
		}
		String expected = """
				{
				  "format_version": 1,
				  "input_sha256": "2311517c7325d79001d387ff8e395de2f41b9e4723fc6093d3c429192bc80840",
				  "rewriting_strategy": "no_strategy",
				  "start": "f(true,s(s(0)),s(|0|))",
				  "stem": [],
				  "loop": [["(r1,any)"], ["(r4,any)"], ["(r2,any)"], ["(r6,any)"], ["(r5,any)"]],
				  "loop_prefix": "root"
				}
				""";
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve("emmes" + verbosity + ".json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"), log.toString());
			assertTrue(log.toString().contains("JSON witness written"), log.toString());
			assertEquals(expected, Files.readString(output));
		}
	}

	/**
	 * Writes a direct unary linear proof through the CLI writer, independently
	 * of verbosity, while preserving the textual proof and its result.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writesDirectUnaryLinearWitness() throws IOException {
		ParserString parser = new ParserString();
		RuleTrs original = parser.parseTrsRule("p(X,Y) -> p(s(X),s(s(Y)))", new HashMap<>());
		var variables = new HashMap<String, Variable>();
		PatternRuleTrs pattern = PatternRuleTrs.tryBuild(
				parser.parseSimplePatternTerm("p(A,B){A->s(A),B->s(s(B))}{A->0,B->0}", variables),
				parser.parseSimplePatternTerm("p(A,B){A->s(A),B->s(s(B))}{A->s(0),B->s(s(0))}", variables), 0,
				PatternRuleTrsProvenance.original(original));
		assertInstanceOf(UnaryLinearCertificate.class,
				pattern.getNonTerminationCertificate().orElseThrow());
		Trs trs = new Trs("linear", List.of(original), "FULL");
		String expected = null;
		for (boolean verbose : List.of(false, true)) {
			Proof proof = new Proof(verbose);
			proof.setResult(Proof.ProofResult.NO);
			proof.setArgument(new ArgumentIclp25(pattern));
			String before = proof.toString();
			Path output = this.directory.resolve("linear-" + verbose + ".json");
			WitnessExporter.export(proof, trs, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter()));
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"p(s(0),s(s(0)))\""), json);
			assertTrue(json.contains("\"loop\": [[\"(r1,any)\"]]"), json);
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			assertEquals(before, proof.toString());
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Writes a refactored special-rule argument independently of verbosity.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writesRefactoredPatternWitness() throws IOException {
		RuleTrs original = new ParserString().parseTrsRule("p(X) -> p(s(X))", new HashMap<>());
		Trs trs = new Trs("refactored", List.of(original), "FULL");
		PatternRuleTrs pattern = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		assertNotNull(pattern.getSpecialRuleCertificate().orElseThrow().refactoring());
		String expected = null;
		for (boolean verbose : List.of(false, true)) {
			Proof proof = new Proof(verbose);
			proof.setResult(Proof.ProofResult.NO);
			proof.setArgument(new ArgumentIclp25(pattern));
			String before = proof.toString();
			Path output = this.directory.resolve("refactored-" + verbose + ".json");
			WitnessExporter.export(proof, trs, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter()));
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"p(0)\""), json);
			assertTrue(json.contains("\"loop\": [[\"(r1,any)\"]]"), json);
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			assertEquals(before, proof.toString());
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Exports an actual unfolded pattern argument through the CLI's writer.
	 * Missing provenance preserves NO and creates no destination.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writesPatternWitnessAndDeclinesMissingHistory() throws IOException {
		ParserString parser = new ParserString();
		RuleTrs entryRule = parser.parseTrsRule("h(X) -> f(X,s(X))", new HashMap<>());
		RuleTrs pumping = parser.parseTrsRule("f(s(X),Y) -> f(X,Y)", new HashMap<>());
		RuleTrs closing = parser.parseTrsRule("f(0,Y) -> g(Y)", new HashMap<>());
		RuleTrs returning = parser.parseTrsRule("g(X) -> h(X)", new HashMap<>());
		Trs trs = new Trs("pattern", List.of(entryRule, pumping, closing, returning), "FULL");
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(entryRule);
		PatternRuleTrs macro = CorrectPatternRuleTrsProducer.collectPatternRulesWithProp9Wst25(pumping, closing)
				.iterator().next();
		PatternRuleTrs tail = macro.unfoldForwardsWith(CorrectPatternRuleTrsProducer.buildTrivialPatternRule(returning),
				new Position(), macro.getRight(), 1);
		PatternRuleTrs pattern = entry.unfoldForwardsWith(tail, new Position(), entry.getRight(), 2);
		assertNotNull(pattern);
		for (boolean supported : List.of(true, false)) {
			PatternRuleTrs candidate = supported ? pattern :
					PatternRuleTrs.tryBuild(pattern.getLeft(), pattern.getRight(), 0);
			Proof proof = new Proof(false);
			proof.setResult(Proof.ProofResult.NO);
			proof.setArgument(new ArgumentIclp25(candidate));
			Path output = this.directory.resolve("pattern-" + supported + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, trs, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			assertEquals(supported, Files.exists(output));
			if (supported) {
				String json = Files.readString(output);
				assertTrue(json.contains("h(s(0))"), json);
				assertTrue(json.contains("(r2,any)"), json);
			} else assertTrue(log.toString().contains("JSON witness unavailable for [Payet, ICLP'25]"));
		}
	}

	/**
	 * Writes a witness from a real automaton proof directly, since earlier CLI
	 * techniques can also prove this simple context loop.
	 *
	 * @throws IOException if parsing or file access fails
	 */
	@Test
	void writeExtractedAutomatonWitness() throws IOException {
		Trs trs = new Trs("automaton", List.of(new ParserString().parseTrsRule(
				"f(X) -> pair(f(X),pair(X,c))", new HashMap<>())), "FULL");
		Proof proof = new TechRegularLanguageNonTermination().run(trs, new AnalysisContext(false, null));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		assertEquals("regular tree language", proof.getArgument().getWitnessKind());
		String before = proof.toString();
		Path output = this.directory.resolve("automaton.json");
		StringWriter log = new StringWriter();
		WitnessExporter.export(proof, trs, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
		String json = Files.readString(output);
		assertTrue(json.contains("\"loop\": [[\"(r1,root)\"]]"), json);
		assertTrue(json.contains("\"loop_prefix\": \"1\""), json);
		assertTrue(log.toString().contains("JSON witness written"));
		assertEquals(before, proof.toString());
	}

	/**
	 * Keeps the automaton's NO result when bounded extraction of the S-rule
	 * produces no loop; checks the actual CLI at every verbosity level.
	 *
	 * @throws IOException if input or output access fails
	 */
	@Test
	void cliPreservesAutomatonProofWhenNoLoopIsExtracted() throws IOException {
		Path input = this.directory.resolve("s-rule.trs");
		Files.writeString(input, "(VAR x y z)\n(RULES a(a(a(s,x),y),z) -> a(a(x,z),a(y,z)))\n");
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve("s-rule" + verbosity + ".json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"), log.toString());
			assertTrue(log.toString().contains("finite-tree-automaton regular language"), log.toString());
			assertTrue(log.toString().contains("JSON witness unavailable for regular tree language"), log.toString());
			assertFalse(Files.exists(output));
		}
	}

	/**
	 * Checks that verbosity does not change the exported JSON witness.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void cliExportsTheSameWitnessInQuietAndVerboseModes() throws IOException {
		Path input = this.directory.resolve("cycle.trs");
		Files.writeString(input, "(VAR x y)\n(RULES f(x) -> g(x) g(y) -> f(y))\n");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(verbosity + "=witness.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			String json = Files.readString(output);
			assertTrue(json.contains("\"loop\": [[\"(r1,root)\", \"(r2,root)\"]]"));
			assertFalse(json.contains("Total number"));
			assertTrue(log.toString().startsWith("NO"));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks that the CLI exports every block of a growth witness, including
	 * the traversal absent from the sampled first phase.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsVariableRepetitionBlocks() throws IOException {
		Path input = this.directory.resolve("growth.trs");
		Files.writeString(input, """
				(VAR x h t)
				(RULES
				  f(tt,x) -> f(isList(x),cons(tt,x))
				  isList(cons(h,t)) -> isList(t)
				  isList(nil) -> tt
				)
				""");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(verbosity + "-growth.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			String json = Files.readString(output);
			assertTrue(log.toString().startsWith("NO"));
			assertTrue(json.contains("\"start\": \"f(tt,nil)\""));
			assertTrue(json.contains(
					"\"loop\": [[\"(r1,root)\"], [\"(r2,1)\"], [\"(r3,1)\"]]"));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks witness provenance through the complete CLI analysis, including
	 * quiet mode where textual unfolding parents are not retained.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsOrdinaryUnfoldingWithOriginalRuleNumbers() throws IOException {
		Path input = this.directory.resolve("unfolding.trs");
		Files.writeString(input, """
				(VAR x)
				(RULES
				  f(s(x)) -> box(g(x))
				  g(x) -> wrap(f(s(s(x))))
				)
				""");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(verbosity + "-unfolding.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"));
			assertTrue(log.toString().contains("[Payet, LOPSTR'18]"), log.toString());
			String json = Files.readString(output);
			assertFalse(json.contains("^#"));
			assertTrue(json.contains("\"loop_prefix\": \"1.1\""));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Exercises recurrent-pair export through the CLI with discarded contexts,
	 * using the same original-rule blocks at every verbosity level.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsRecurrentPairsWithContexts() throws IOException {
		Path input = this.directory.resolve("recurrent.trs");
		Files.writeString(input, """
				(VAR x y)
				(RULES
				  f(x,s(s(s(y)))) -> box(f(s(s(x)),s(y)))
				  f(x,s(s(s(z)))) -> wrap(f(z,s(s(s(s(s(s(s(x)))))))))
				)
				""");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(verbosity + "-recurrent.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"));
			assertTrue(log.toString().contains("[Payet, LOPSTR'18 + JAR'24 + LOPSTR'25]"), log.toString());
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"f(z,s(s(s(z))))\""));
			assertTrue(json.contains("\"loop\": [[\"(r2,any)\"], [\"(r1,any)\"]]"));
			assertTrue(json.contains("\"loop_prefix\": \"root\""));
			assertFalse(json.contains("^#"));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks elementary counter export through the CLI at every verbosity.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsElementaryUnaryCounters() throws IOException {
		checkCounterCli("elementary", """
				f(x,s(y)) -> f(d(x),y)
				f(x,z) -> f(s(z),x)
				d(z) -> z
				d(s(x)) -> s(s(d(x)))
				""", "f(s(z),s(s(z)))",
				"[[\"(r1,root)\"], [\"(r4,any)\"], [\"(r3,any)\"], [\"(r2,root)\"]]");
	}

	/**
	 * Checks arithmetic export for both addition forms through the full CLI.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsArithmeticUnaryCounters() throws IOException {
		for (boolean constructor : List.of(false, true)) {
			String rules = """
					g(ok,x,y) -> g(greater(x,y),twice(x),next(y))
					greater(next(x),zero) -> ok
					greater(next(x),next(y)) -> greater(x,y)
					twice(x) -> mult(x,next(next(zero)))
					mult(zero,y) -> zero
					mult(next(x),y) -> add(y,mult(x,y))
					add(zero,y) -> y
					""" + (constructor ? "add(next(x),y) -> next(add(x,y))" :
							"add(next(x),y) -> add(x,next(y))");
			checkCounterCli("arithmetic-" + constructor, rules,
					"g(ok,next(next(zero)),next(zero))",
					"[[\"(r1,root)\"], [\"(r3,1)\"], [\"(r2,1)\"], [\"(r4,2)\"], " +
							"[\"(r6,any)\"], [\"(r5,any)\"], [\"(r8,any)\", \"(r8,any)\", \"(r7,any)\"]]");
		}
	}

	/**
	 * Verifies the winning technique, expected JSON fields and verbosity
	 * independence for a complete unary-counter TRS.
	 *
	 * @param name the unique file-name component
	 * @param rules the complete input rule text
	 * @param start the expected starting term
	 * @param loop the expected JSON loop value
	 * @throws IOException if test input or witness file access fails
	 */
	private void checkCounterCli(String name, String rules, String start, String loop) throws IOException {
		checkGrowthCli(name, rules, start, loop, "bounded unary-counter growth recognition");
	}

	/**
	 * Checks all guarded counter schemas, including both addition presentations.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsGuardedCountersAtEveryVerbosity() throws IOException {
		String technique = "bounded guarded unary-counter growth recognition";
		checkGrowthCli("countdown", """
				w(ok,x,y) -> c(gt(x,zero),x,y)
				c(ok,s(x),y) -> w(gt(y,zero),x,y)
				c(no,x,y) -> w(gt(s(y),zero),s(y),s(y))
				gt(s(x),zero) -> ok
				gt(zero,x) -> no
				""", "w(ok,s(zero),s(zero))",
				"[[\"(r1,root)\", \"(r4,1)\", \"(r2,root)\", \"(r4,1)\"], " +
						"[\"(r1,root)\", \"(r5,1)\", \"(r3,root)\", \"(r4,1)\"]]", technique);
		for (boolean constructor : List.of(false, true)) {
			String addition = "add(zero,y) -> y " + (constructor ?
					"add(s(x),y) -> s(add(x,y))" : "add(s(x),y) -> add(x,s(y))");
			checkGrowthCli("signed-" + constructor, """
					w(ok,x,y) -> w(both(nz(y),positive(x)),minus(x,y),y)
					nz(neg(s(x))) -> ok
					positive(pos(s(x))) -> ok
					both(ok,ok) -> ok
					minus(pos(x),neg(y)) -> pos(add(x,y))
					""" + addition, "w(ok,pos(s(zero)),neg(s(zero)))",
					"[[\"(r1,root)\", \"(r2,1.1)\", \"(r3,1.2)\", \"(r4,1)\", \"(r5,2)\"], " +
							"[\"(r7,any)\"], [\"(r6,any)\"]]", technique);
			checkGrowthCli("comparison-" + constructor, """
					w(ok,s(s(s(x)))) -> w(gt(s(s(s(x))),s(zero)),f(s(s(s(x)))))
					gt(s(x),s(y)) -> gt(x,y)
					gt(s(x),zero) -> ok
					f(x) -> choice(neq(x,s(s(zero))),x)
					neq(s(x),s(y)) -> neq(x,y)
					neq(s(x),zero) -> ok
					choice(ok,x) -> add(x,s(zero))
					""" + addition, "w(ok,s(s(s(zero))))",
					"[[\"(r1,root)\", \"(r2,1)\", \"(r3,1)\", \"(r4,2)\", " +
							"\"(r5,2.1)\", \"(r5,2.1)\", \"(r6,2.1)\", \"(r7,2)\"], " +
							"[\"(r9,any)\"], [\"(r8,any)\"]]", technique);
		}
	}

	/**
	 * Checks all evaluator schemas through the full CLI analysis.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsGuardedEvaluatorsAtEveryVerbosity() throws IOException {
		String technique = "bounded guarded evaluator-growth recognition";
		checkGrowthCli("natural-list", """
				produce(x) -> branch(list(x),x)
				branch(ok,node(x,y)) -> produce(node(next(x),node(x,y)))
				list(node(x,y)) -> both(nat(x),list(y))
				list(empty) -> ok
				nat(next(x)) -> nat(x)
				nat(zero) -> ok
				both(ok,ok) -> ok
				""", "produce(node(zero,empty))",
				"[[\"(r1,root)\"], [\"(r3,any)\"], [\"(r5,any)\"], [\"(r6,any)\"], " +
						"[\"(r4,any)\"], [\"(r7,any)\"], [\"(r2,root)\"]]", technique);
		checkGrowthCli("generated-list", """
				produce(x) -> branch(list(generate(x)),next(x))
				branch(ok,x) -> produce(x)
				generate(next(x)) -> node(next(x),generate(x))
				generate(zero) -> empty
				list(node(x,y)) -> list(y)
				list(empty) -> ok
				""", "produce(zero)",
				"[[\"(r1,root)\"], [\"(r3,any)\"], [\"(r4,any)\"], [\"(r5,1)\"], " +
						"[\"(r6,1)\"], [\"(r2,root)\"]]", technique);
		checkGrowthCli("guarded-doubling", """
				state(ok,ok,x,next(y)) -> state(nat(x),nat(y),next(x),twice(next(y)))
				nat(next(x)) -> nat(x)
				nat(zero) -> ok
				twice(next(x)) -> next(next(twice(x)))
				twice(zero) -> zero
				""", "state(ok,ok,zero,next(zero))",
				"[[\"(r1,root)\"], [\"(r2,1)\"], [\"(r3,1)\"], [\"(r2,2)\"], " +
						"[\"(r3,2)\"], [\"(r4,any)\"], [\"(r5,any)\"]]", technique);
	}

	/**
	 * Checks guarded context growth with one and two core phases through the CLI.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsGuardedContextsAtEveryVerbosity() throws IOException {
		String shell = """
				proper(s(x)) -> s(proper(x))
				s(ok(x)) -> ok(s(x))
				s(mark(x)) -> mark(s(x))
				work(s(x)) -> s(work(x))
				top(mark(x)) -> top(proper(x))
				top(ok(x)) -> top(work(x))
				""";
		String technique = "bounded guarded context-growth search";
		checkGrowthCli("single-context", "work(a) -> mark(s(a)) proper(a) -> ok(a) " + shell,
				"top(work(a))",
				"[[\"(r1,any)\"], [\"(r5,any)\"], [\"(r7,root)\"], [\"(r3,any)\"], " +
						"[\"(r3,any)\", \"(r2,any)\", \"(r4,any)\"], [\"(r4,any)\"], " +
						"[\"(r8,root)\"], [\"(r6,any)\"]]", technique);
		checkGrowthCli("multi-context", """
				work(a) -> mark(b)
				proper(b) -> ok(b)
				work(b) -> mark(s(a))
				proper(a) -> ok(a)
				""" + shell, "top(work(a))",
				"[[\"(r1,any)\"], [\"(r7,any)\"], [\"(r9,root)\"], [\"(r5,any)\"], " +
						"[\"(r2,any)\"], [\"(r6,any)\"], [\"(r10,root)\"], [\"(r8,any)\"], " +
						"[\"(r3,any)\"], [\"(r7,any)\"], [\"(r9,root)\"], [\"(r5,any)\"], " +
						"[\"(r5,any)\", \"(r4,any)\", \"(r6,any)\"], [\"(r6,any)\"], " +
						"[\"(r10,root)\"], [\"(r8,any)\"]]", technique);
	}

	/**
	 * Verifies the selected growth technique and JSON at all verbosity levels.
	 *
	 * @param name the unique file-name component
	 * @param rules the complete input rule text
	 * @param start the expected starting term
	 * @param loop the expected JSON loop value
	 * @param technique the expected winning technique
	 * @throws IOException if test input or witness file access fails
	 */
	private void checkGrowthCli(String name, String rules, String start, String loop,
			String technique) throws IOException {
		Path input = this.directory.resolve(name + "-growth.trs");
		Files.writeString(input, "(VAR x y)\n(RULES " + rules + ")\n");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(name + verbosity + "-growth.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"));
			assertTrue(log.toString().contains(technique), log.toString());
			String json = Files.readString(output);
			assertTrue(json.contains("\"start\": \"" + start + "\""));
			assertTrue(json.contains("\"loop\": " + loop), json);
			assertTrue(json.contains("\"loop_prefix\": \"root\""));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks all marker-shuttle variants through the complete CLI analysis.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsMarkerShuttlesAtEveryVerbosity() throws IOException {
		checkMarkerCli("path", "b(l(x)) -> b(r(x)) r(b(x)) -> l(a(b(x)))",
				"[[\"(r4,any)\"], [\"(r1,any)\"], [\"(r3,root)\"], [\"(r2,any)\"]]");
		String binaryLoop = "[[\"(r3,root)\"], [\"(r2,any)\"], [\"(r4,any)\"], " +
				"[\"(r1,any)\"], [\"(r2,any)\"], [\"(r4,any)\"], [\"(r1,any)\"]]";
		checkMarkerCli("binary", "f(l(x),l(y)) -> f(a(r(x)),r(y)) r(b(x)) -> l(b(x))", binaryLoop);
		checkMarkerCli("swap", "f(l(x),l(y)) -> f(a(r(y)),r(x)) r(b(x)) -> l(b(x))", binaryLoop);
	}

	/**
	 * Verifies the winning technique, action blocks and verbosity independence
	 * for one marker schema, without changing the analysis order.
	 *
	 * @param name the unique file-name component
	 * @param schemaRules the switch or trigger and pump or reset rules
	 * @param expectedLoop the expected JSON loop value
	 * @throws IOException if test input or witness file access fails
	 */
	private void checkMarkerCli(String name, String schemaRules, String expectedLoop) throws IOException {
		checkShuttleCli(name, "a(l(x)) -> l(a(x)) r(a(x)) -> a(r(x)) " + schemaRules, expectedLoop);
	}

	/**
	 * Checks expanding and parity-controlled modular shuttles through the CLI.
	 *
	 * @throws IOException if test input or witness file access fails
	 */
	@Test
	void cliExportsModularBlockShuttlesAtEveryVerbosity() throws IOException {
		checkShuttleCli("expanding-block", """
				step(left(x)) -> left(step(x))
				right(step(step(x))) -> step(step(step(right(x))))
				wall(left(x)) -> wall(right(step(x)))
				right(wall(x)) -> left(wall(x))
				right(step(wall(x))) -> left(step(wall(x)))
				""", "[[\"(r3,root)\"], [\"(r2,any)\"], [\"(r5,any)\"], [\"(r4,any)\"], [\"(r1,any)\"]]");
		checkShuttleCli("parity-block", """
				step(step(left(x))) -> left(step(step(x)))
				right(step(x)) -> step(right(x))
				wall(left(x)) -> wall(right(x))
				right(wall(x)) -> left(step(wall(x)))
				right(wall(x)) -> step(left(wall(x)))
				""", "[[\"(r3,root)\"], [\"(r2,any)\"], [\"(r4,any)\"], [\"(r5,any)\"], [\"(r1,any)\"]]");
	}

	/**
	 * Verifies the winning technique, expected blocks and identical JSON at all
	 * verbosity levels for a complete shuttle TRS.
	 *
	 * @param name the unique file-name component
	 * @param rules the complete input rule text
	 * @param expectedLoop the expected JSON loop value
	 * @throws IOException if test input or witness file access fails
	 */
	private void checkShuttleCli(String name, String rules, String expectedLoop) throws IOException {
		Path input = this.directory.resolve(name + "-shuttle.trs");
		Files.writeString(input, "(VAR x y)\n(RULES " + rules + ")\n");
		String expected = null;
		for (String verbosity : List.of("-prove", "-v", "-vv")) {
			Path output = this.directory.resolve(name + verbosity + "-shuttle.json");
			StringWriter log = new StringWriter();
			new NtiRunner().analyze(Options.parse(new String[] {
					input.toString(), verbosity, "-witness-json=" + output }), printer(log));
			assertTrue(log.toString().startsWith("NO"));
			assertTrue(log.toString().contains("bounded unary-shuttle growth recognition"), log.toString());
			String json = Files.readString(output);
			assertTrue(json.contains("\"loop\": " + expectedLoop), json);
			assertTrue(json.contains("\"loop_prefix\": \"root\""));
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks that unavailable witnesses do not create output files.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void unsupportedNoAndNonNegativeResultsDoNotCreateFiles() throws IOException {
		for (Proof.ProofResult result : Proof.ProofResult.values()) {
			Proof proof = new AnalysisContext(false, null).createProof();
			proof.setResult(result);
			proof.setArgument("not exportable");
			Path output = this.directory.resolve(result + ".json");
			StringWriter log = new StringWriter();
			WitnessExporter.export(proof, null, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(log));
			assertFalse(Files.exists(output));
			assertEquals(result, proof.getResult());
			assertTrue(log.toString().contains(result == Proof.ProofResult.NO ?
					"unavailable" : "not written"));
		}
	}

	/**
	 * Checks that the input file cannot be used as the witness destination.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void refuseToOverwriteTheInputBeforeReadingIt() throws IOException {
		Path input = this.directory.resolve("input.trs");
		Files.writeString(input, "deliberately invalid input");
		IOException failure = assertThrows(IOException.class, () -> new NtiRunner().analyze(
				Options.parse(new String[] { input.toString(), "-witness-json=" + input }),
				printer(new StringWriter())));
		assertTrue(failure.getMessage().contains("already exists"));
		assertEquals("deliberately invalid input", Files.readString(input));
	}

	/**
	 * Checks destination preservation and cleanup when export cannot finish.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void preserveDestinationCreatedDuringAnalysisAndRemoveTemporaryFile() throws IOException {
		Trs trs = new Trs("test", List.of(new ParserString().parseTrsRule(
				"f(X) -> f(X)", new HashMap<>())), "FULL");
		Proof proof = new TechRootVariantCycle().run(trs, new AnalysisContext(false, null));
		Path output = this.directory.resolve("existing.json");
		WitnessExporter.checkDestination(output);
		Files.writeString(output, "keep me");
		assertThrows(IOException.class,
				() -> WitnessExporter.export(proof, trs, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad", output, printer(new StringWriter())));
		assertEquals("keep me", Files.readString(output));
		try (var files = Files.list(this.directory)) {
			assertEquals(List.of(output), files.toList());
		}
	}

	/**
	 * Builds a quiet printer that does not own the supplied log writer.
	 *
	 * @param log the writer receiving output
	 * @return the printer used by the export tests
	 */
	private static Printer printer(StringWriter log) {
		return new Printer(new PrintWriter(log), false, false);
	}
}
