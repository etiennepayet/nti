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

package fr.univreunion.nti.program.witness;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.stream.IntStream;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechUnaryShuttleGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Independently replays marker-shuttle blocks at explicitly chosen positions.
 * The schema induction, rather than this finite replay, establishes validity.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class MarkerShuttleWitnessTest {
	/**
	 * Checks root and nested switching, non-ground nonlinear tails, zero initial
	 * transport and the same JSON at every verbosity and both input orders.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void pathMarkersFollowTheSelectedSpine() throws IOException {
		for (boolean nested : List.of(false, true))
			for (boolean reverse : List.of(false, true))
				checkPathModes(nested, reverse);
	}

	/**
	 * Checks path export and replays eight passes for each verbosity.
	 *
	 * @param nested whether the switch is below a branching context
	 * @param reverse whether input rules are reversed
	 * @throws IOException if a rule or term cannot be parsed
	 */
	private static void checkPathModes(boolean nested, boolean reverse) throws IOException {
		String expectedJson = null;
		for (Verbosity verbosity : Verbosity.values()) {
			String tail = nested ? "base(T,T)" : "z";
			List<String> texts = List.of("a(l(X)) -> l(a(X))", "r(a(X)) -> a(r(X))",
					context("l(X)", nested) + " -> " + context("r(X)", nested),
					"r(" + tail + ") -> l(a(" + tail + "))");
			Export exported = export(texts, reverse, verbosity);
			DerivationWitness witness = exported.witness();
			assertEquals(List.of("any", "any", "root", "any"),
					witness.loop().stream().map(block -> block.getFirst().position()).toList());
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expectedJson != null) assertEquals(expectedJson, json);
			expectedJson = json;
			replayPath(exported, nested, tail);
		}
	}

	/**
	 * Replays rotated path phases with counts 1,k,1,k+1.
	 *
	 * @param exported the witness and its original rules
	 * @param nested whether the switch is below a branching context
	 * @param tail the common marker tail
	 * @throws IOException if a term cannot be parsed
	 */
	private static void replayPath(Export exported, boolean nested, String tail) throws IOException {
		Term current = parse(exported.witness().start());
		Position prefix = nested ? new Position(1).addLast(1) : new Position();
		assertTrue(current.isVariantOf(parse(context("r(" + tail + ")", nested))));
		for (int pass = 0; pass < 8; pass++) {
			current = block(current, exported, 0, positions(prefix, pass, 1, 1));
			current = block(current, exported, 1, positions(prefix, pass - 1, pass, -1));
			current = block(current, exported, 2, List.of(new Position()));
			current = block(current, exported, 3, positions(prefix, 0, pass + 1, 1));
			Term expected = parse(context(tower("r(" + tail + ")", pass + 1), nested));
			assertTrue(current.isVariantOf(expected), "path pass " + pass + ": " + current);
		}
	}

	/**
	 * Checks both triggers, including zero transport in either argument and
	 * the permutation-dependent recurrence of the two counters.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void binaryMarkersSupportBothTriggerOrientations() throws IOException {
		for (boolean swap : List.of(false, true))
			for (boolean reverse : List.of(false, true))
				checkBinaryModes(swap, reverse);
	}

	/**
	 * Checks binary export and replays eight passes for each verbosity.
	 *
	 * @param swap whether the trigger exchanges the two counters
	 * @param reverse whether input rules are reversed
	 * @throws IOException if a rule or term cannot be parsed
	 */
	private static void checkBinaryModes(boolean swap, boolean reverse) throws IOException {
		String expectedJson = null;
		for (Verbosity verbosity : Verbosity.values()) {
			List<String> texts = List.of("a(l(X)) -> l(a(X))", "r(a(X)) -> a(r(X))",
					"f(l(X),l(Y)) -> f(a(r(" + (swap ? "Y" : "X") + ")),r(" +
							(swap ? "X" : "Y") + "))", "r(base(T,T)) -> l(base(T,T))");
			Export exported = export(texts, reverse, verbosity);
			assertEquals(List.of("root", "any", "any", "any", "any", "any", "any"),
					exported.witness().loop().stream().map(block -> block.getFirst().position()).toList());
			String json = WitnessJson.serialize(exported.witness(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expectedJson != null) assertEquals(expectedJson, json);
			expectedJson = json;
			replayBinary(exported, swap);
		}
	}

	/**
	 * Replays binary phases with counts 1,u,1,u+1,v,1,v, explicitly selecting
	 * the first or second argument even though both may admit the same rule.
	 *
	 * @param exported the witness and its original rules
	 * @param swap whether the trigger exchanges the two counters
	 * @throws IOException if a term cannot be parsed
	 */
	private static void replayBinary(Export exported, boolean swap) throws IOException {
		Term current = parse(exported.witness().start());
		int p = 1;
		int q = 0;
		assertTrue(current.isVariantOf(parse(binaryState(p, q))));
		for (int pass = 0; pass < 8; pass++) {
			int u = swap ? q : p;
			int v = swap ? p : q;
			current = block(current, exported, 0, List.of(new Position()));
			current = block(current, exported, 1, positions(new Position(0), 1, u, 1));
			current = block(current, exported, 2, positions(new Position(0), u + 1, 1, 1));
			current = block(current, exported, 3, positions(new Position(0), u, u + 1, -1));
			current = block(current, exported, 4, positions(new Position(1), 0, v, 1));
			current = block(current, exported, 5, positions(new Position(1), v, 1, 1));
			current = block(current, exported, 6, positions(new Position(1), v - 1, v, -1));
			p = u + 1;
			q = v;
			assertEquals(pass + 2, p + q);
			assertTrue(current.isVariantOf(parse(binaryState(p, q))), "binary pass " + pass + ": " + current);
		}
	}

	/**
	 * Checks input identities when the same rules are reordered for export,
	 * and rejects a different program instead of reusing stored rule numbers.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void exportNumbersRulesInTheSuppliedOriginalTrs() throws IOException {
		List<RuleTrs> rules = rules(List.of("a(l(X)) -> l(a(X))", "r(a(X)) -> a(r(X))",
				"b(l(X)) -> b(r(X))", "r(z) -> l(a(z))"));
		Trs trs = new Trs("original", rules, "FULL");
		Argument argument = new TechUnaryShuttleGrowth().run(trs,
				new AnalysisContext(false, null)).getArgument();
		assertNotNull(argument);
		assertTrue(argument.getWitness(null).isEmpty());
		Collections.reverse(rules);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", rules, "FULL")).orElseThrow();
		assertEquals(List.of(1, 4, 2, 3), witness.loop().stream()
				.map(block -> block.getFirst().ruleNumber()).toList());
		Trs foreign = new Trs("foreign", rules(List.of("x -> y")), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * Verifies that incomplete marker schemas do not produce a proof to export.
	 *
	 * @throws IOException if a rule cannot be parsed
	 */
	@Test
	void incompleteSchemasRemainInconclusive() throws IOException {
		for (String last : List.of("r(z) -> l(z)", "r(z) -> l(a(a(z)))")) {
			Trs trs = new Trs("incomplete", rules(List.of("a(l(X)) -> l(a(X))",
					"r(a(X)) -> a(r(X))", "b(l(X)) -> b(r(X))", last)), "FULL");
			Proof proof = new TechUnaryShuttleGrowth().run(trs, new AnalysisContext(false, null));
			assertEquals(Proof.ProofResult.MAYBE, proof.getResult());
		}
	}

	/**
	 * Runs the actual technique and checks repeatable export without modifying
	 * its proof or the original rules. An unrelated rule checks input numbering.
	 *
	 * @param texts the schema rules
	 * @param reverse whether input rules are reversed
	 * @param verbosity the proof verbosity
	 * @return the original rules and the exported witness
	 * @throws IOException if a rule cannot be parsed
	 */
	private static Export export(List<String> texts, boolean reverse, Verbosity verbosity) throws IOException {
		List<String> ordered = new ArrayList<>(texts);
		ordered.addFirst("unused(dummy) -> dummy");
		if (reverse) Collections.reverse(ordered);
		List<RuleTrs> rules = rules(ordered);
		Trs trs = new Trs("marker", rules, "FULL");
		String before = rules.toString();
		Proof proof = new TechUnaryShuttleGrowth().run(trs, new AnalysisContext(verbosity, null, true));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		Argument argument = proof.getArgument();
		String certificate = argument.toString();
		DerivationWitness witness = argument.getWitness(trs).orElseThrow();
		assertEquals(witness, argument.getWitness(trs).orElseThrow());
		assertEquals(before, rules.toString());
		assertEquals(certificate, argument.toString());
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertEquals("root", witness.loopPrefix());
		assertTrue(witness.stem().isEmpty());
		return new Export(rules, witness);
	}

	/**
	 * Replays one singleton block at explicitly chosen positions.
	 *
	 * @param term the source term
	 * @param exported the witness and original rules
	 * @param index the zero-based block index
	 * @param positions the chosen position for each repetition
	 * @return the rewritten term
	 */
	private static Term block(Term term, Export exported, int index, List<Position> positions) {
		List<WitnessAction> block = exported.witness().loop().get(index);
		assertEquals(1, block.size());
		WitnessAction action = block.getFirst();
		if (index == 0) assertFalse(positions.isEmpty());
		Term current = term;
		for (Position position : positions) {
			assertTrue(action.position().equals("any") ||
					action.position().equals(WitnessAction.formatPosition(position)));
			RuleTrs rule = exported.rules().get(action.ruleNumber() - 1).deepCopy();
			Substitution substitution = new Substitution();
			assertTrue(rule.getLeft().isMoreGeneralThan(current.get(position), substitution),
					"Cannot apply " + action + " at " + position + " to " + current);
			current = current.replace(position, rule.getRight().apply(substitution));
		}
		return current;
	}

	/**
	 * Builds successive positions down or up a unary spine.
	 *
	 * @param prefix the position at the top of the spine
	 * @param depth the first depth
	 * @param count the number of positions, possibly zero
	 * @param stride the depth change, either 1 or -1
	 * @return the chosen positions in execution order
	 */
	private static List<Position> positions(Position prefix, int depth, int count, int stride) {
		return IntStream.range(0, count).mapToObj(i -> {
			Position position = prefix;
			for (int j = 0; j < depth + i * stride; j++) position = position.addLast(0);
			return position;
		}).toList();
	}

	/**
	 * Wraps a marker in the test's fixed context.
	 *
	 * @param marker the term at the selected position
	 * @param nested whether a branching context is used
	 * @return the contextual term text
	 */
	private static String context(String marker, boolean nested) {
		return nested ? "frame(U,node(V," + marker + "),U)" : marker;
	}

	/**
	 * Renders the expected binary state with a shared nonlinear tail.
	 *
	 * @param first the first counter
	 * @param second the second counter
	 * @return the expected state text
	 */
	private static String binaryState(int first, int second) {
		return "f(l(" + tower("base(T,T)", first) + "),l(" + tower("base(T,T)", second) + "))";
	}

	/**
	 * Renders a unary counter independently of the producing proof.
	 *
	 * @param tail the base term
	 * @param count the number of unary constructors
	 * @return the unary term text
	 */
	private static String tower(String tail, int count) {
		return "a(".repeat(count) + tail + ")".repeat(count);
	}

	/**
	 * Parses a term with its own variable scope.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if the term cannot be parsed
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Parses input rules with separate variable scopes.
	 *
	 * @param texts the rule texts in input order
	 * @return the parsed rules
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> rules(List<String> texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}

	/**
	 * The data needed for independent witness replay.
	 *
	 * @param rules the original input rules
	 * @param witness the exported witness
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Export(List<RuleTrs> rules, DerivationWitness witness) {}
}
