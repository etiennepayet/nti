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

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechUnaryCounterGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Independently replays elementary counter exports across multiple resets.
 * Infinite validity follows from the positive-counter invariant in the schema.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class UnaryCounterWitnessTest {
	private static final List<String> RULES = List.of(
			"unused(c) -> c", "state(X,next(Y)) -> state(twice(X),Y)",
			"state(X,zero) -> state(next(zero),X)", "twice(zero) -> zero",
			"twice(next(X)) -> next(next(twice(X)))");

	/**
	 * Checks renamed symbols, unused input rules, both input orders and identical
	 * JSON across verbosity modes, with two resets and skipped reset blocks.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void replaysGrowingDoublingsAndOptionalResets() throws IOException {
		for (boolean reverse : List.of(false, true)) checkModes(reverse);
	}

	/**
	 * Runs export and replay in each verbosity mode without changing the proof.
	 *
	 * @param reverse whether the input rules are reversed
	 * @throws IOException if a rule or term cannot be parsed
	 */
	private static void checkModes(boolean reverse) throws IOException {
		String expected = null;
		for (Verbosity verbosity : Verbosity.values()) {
			List<RuleTrs> rules = rules(RULES);
			if (reverse) Collections.reverse(rules);
			Trs trs = new Trs("counter", rules, "FULL");
			String before = rules.toString();
			Proof proof = new TechUnaryCounterGrowth().run(trs, new AnalysisContext(verbosity, null, true));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			Argument argument = proof.getArgument();
			String certificate = argument.toString();
			DerivationWitness witness = argument.getWitness(trs).orElseThrow();
			assertEquals(witness, argument.getWitness(trs).orElseThrow());
			assertEquals(certificate, argument.toString());
			assertEquals(before, rules.toString());
			checkBlocks(witness, reverse);
			replay(witness, rules);
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected != null) assertEquals(expected, json);
			expected = json;
		}
	}

	/**
	 * Checks rule identities when the supplied original TRS is reordered.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void numbersRulesFromTheSuppliedOriginalProgram() throws IOException {
		List<RuleTrs> rules = rules(RULES);
		Trs original = new Trs("original", rules, "FULL");
		Argument argument = new TechUnaryCounterGrowth().run(original,
				new AnalysisContext(false, null)).getArgument();
		assertNotNull(argument);
		assertTrue(argument.getWitness(null).isEmpty());
		Collections.reverse(rules);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", rules, "FULL")).orElseThrow();
		checkBlocks(witness, true);
		replay(witness, rules);
		Trs foreign = new Trs("foreign", rules(RULES), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * Checks the seven arithmetic blocks for both supported addition presentations.
	 *
	 * @throws IOException if a rule cannot be parsed
	 */
	@Test
	void arithmeticCounterWitnessesUseSevenBlocks() throws IOException {
		for (String addition : List.of("add(next(X),Y) -> add(X,next(Y))",
				"add(next(X),Y) -> next(add(X,Y))")) {
			Trs trs = new Trs("arithmetic", rules(List.of(
					"g(ok,X,Y) -> g(greater(X,Y),twice(X),next(Y))",
					"greater(next(X),zero) -> ok",
					"greater(next(X),next(Y)) -> greater(X,Y)",
					"twice(X) -> mult(X,next(next(zero)))", "mult(zero,Y) -> zero",
					"mult(next(X),Y) -> add(Y,mult(X,Y))", "add(zero,Y) -> Y", addition)), "FULL");
			Proof proof = new TechUnaryCounterGrowth().run(trs, new AnalysisContext(false, null));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			DerivationWitness witness = proof.getArgument().getWitness(trs).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "root")),
					List.of(new WitnessAction(3, "1")), List.of(new WitnessAction(2, "1")),
					List.of(new WitnessAction(4, "2")), List.of(new WitnessAction(6, "any")),
					List.of(new WitnessAction(5, "any")), List.of(new WitnessAction(8, "any"),
							new WitnessAction(8, "any"), new WitnessAction(7, "any"))), witness.loop());
		}
	}

	/**
	 * Checks the exact four blocks and their input-order numbers.
	 *
	 * @param witness the exported witness
	 * @param reverse whether the input rules are reversed
	 */
	private static void checkBlocks(DerivationWitness witness, boolean reverse) {
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		List<Integer> numbers = reverse ? List.of(4, 1, 2, 3) : List.of(2, 5, 4, 3);
		List<String> positions = List.of("root", "any", "any", "root");
		List<List<WitnessAction>> expected = new ArrayList<>();
		for (int i = 0; i < numbers.size(); i++)
			expected.add(List.of(new WitnessAction(numbers.get(i), positions.get(i))));
		assertEquals(expected, witness.loop());
	}

	/**
	 * Replays eight decrement/doubling passes, crossing resets after passes 1
	 * and 5. Explicit positions check movement through two constructors per
	 * recursive doubling. The next exponential phase need not be materialized.
	 *
	 * @param witness the exported witness
	 * @param rules the input rules in numbering order
	 * @throws IOException if a term cannot be parsed
	 */
	private static void replay(DerivationWitness witness, List<RuleTrs> rules) throws IOException {
		Term current = parse(witness.start());
		int p = 1;
		int q = 2;
		int resets = 0;
		assertTrue(current.deepEquals(parse(state(p, q))));
		for (int pass = 0; pass < 8; pass++) {
			current = apply(current, rules, witness.loop().get(0), 0);
			for (int i = 0; i < p; i++)
				current = apply(current, rules, witness.loop().get(1), 1 + 2 * i);
			current = apply(current, rules, witness.loop().get(2), 1 + 2 * p);
			assertTrue(current.deepEquals(parse(state(2 * p, q - 1))));
			p *= 2;
			q--;
			if (q == 0) {
				current = apply(current, rules, witness.loop().get(3), 0);
				q = p;
				p = 1;
				resets++;
			}
			assertTrue(p > 0 && q > 0);
			assertTrue(current.deepEquals(parse(state(p, q))), "pass " + pass);
		}
		assertEquals(2, resets);
		assertEquals(4, p);
		assertEquals(14, q);
	}

	/**
	 * Replays a singleton action at an explicitly chosen unary depth.
	 *
	 * @param source the source term
	 * @param rules the original input rules
	 * @param block the exported singleton block
	 * @param depth the chosen depth, zero for the root
	 * @return the rewritten term
	 */
	private static Term apply(Term source, List<RuleTrs> rules, List<WitnessAction> block, int depth) {
		assertEquals(1, block.size());
		WitnessAction action = block.getFirst();
		Position position = new Position();
		for (int i = 0; i < depth; i++) position = position.addLast(0);
		assertTrue(action.position().equals("any") ||
				action.position().equals(WitnessAction.formatPosition(position)));
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(source.get(position), substitution));
		return source.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Renders the state independently of the producing proof.
	 *
	 * @param p the first counter
	 * @param q the second counter
	 * @return the expected state text
	 */
	private static String state(int p, int q) {
		return "state(" + "next(".repeat(p) + "zero" + ")".repeat(p) + "," +
				"next(".repeat(q) + "zero" + ")".repeat(q) + ")";
	}

	/**
	 * Parses a term with fresh variables.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if the term cannot be parsed
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Parses rules with separate variable scopes.
	 *
	 * @param texts the rule texts
	 * @return the parsed input rules
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> rules(List<String> texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}
}
