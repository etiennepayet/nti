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
 * Replays arithmetic witnesses using explicit nested-call positions for both
 * addition presentations. The schema invariant proves infinite continuation.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class ArithmeticCounterWitnessTest {
	/**
	 * Checks both addition forms, input orders and all verbosity modes. Each
	 * export is replayed through five passes with increasing repetition counts.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void bothAdditionFormsRealizeTheSameBlocks() throws IOException {
		for (boolean reverse : List.of(false, true))
			assertEquals(checkModes(false, reverse), checkModes(true, reverse));
	}

	/**
	 * Checks original identities when the supplied rules are reordered, including
	 * both copies of the addition action in the final block.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void originalRuleNumberingSurvivesReordering() throws IOException {
		List<RuleTrs> rules = rules(true);
		Argument argument = new TechUnaryCounterGrowth().run(new Trs("original", rules, "FULL"),
				new AnalysisContext(false, null)).getArgument();
		assertNotNull(argument);
		assertTrue(argument.getWitness(null).isEmpty());
		Collections.reverse(rules);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", rules, "FULL")).orElseThrow();
		checkBlocks(witness, true);
		replay(witness, rules, true);
		Trs foreign = new Trs("foreign", rules(true), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * Checks repeatable export, unchanged proof data and JSON across verbosity.
	 *
	 * @param constructor whether addition places the constructor outside the call
	 * @param reverse whether input rules are reversed
	 * @return the JSON shared by all verbosity modes
	 * @throws IOException if a rule or term cannot be parsed
	 */
	private static String checkModes(boolean constructor, boolean reverse) throws IOException {
		String expected = null;
		for (Verbosity verbosity : Verbosity.values()) {
			List<RuleTrs> rules = rules(constructor);
			if (reverse) Collections.reverse(rules);
			Trs trs = new Trs("arithmetic", rules, "FULL");
			String before = rules.toString();
			Proof proof = new TechUnaryCounterGrowth().run(trs, new AnalysisContext(verbosity, null, true));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			Argument argument = proof.getArgument();
			String certificate = argument.toString();
			DerivationWitness witness = argument.getWitness(trs).orElseThrow();
			assertEquals(witness, argument.getWitness(trs).orElseThrow());
			checkBlocks(witness, reverse);
			replay(witness, rules, constructor);
			assertEquals(before, rules.toString());
			assertEquals(certificate, argument.toString());
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected != null) assertEquals(expected, json);
			expected = json;
		}
		return expected;
	}

	/**
	 * Checks all seven blocks, including the ordered addition triple.
	 *
	 * @param witness the exported witness
	 * @param reverse whether input rules are reversed
	 */
	private static void checkBlocks(DerivationWitness witness, boolean reverse) {
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		List<Integer> numbers = List.of(2, 4, 3, 5, 7, 6, 9, 9, 8);
		List<String> positions = List.of("root", "1", "1", "2", "any", "any", "any", "any", "any");
		List<WitnessAction> actions = new ArrayList<>();
		for (int i = 0; i < numbers.size(); i++)
			actions.add(new WitnessAction(reverse ? 10 - numbers.get(i) : numbers.get(i), positions.get(i)));
		List<List<WitnessAction>> blocks = new ArrayList<>();
		for (int i = 0; i < 6; i++) blocks.add(List.of(actions.get(i)));
		blocks.add(actions.subList(6, 9));
		assertEquals(blocks, witness.loop());
	}

	/**
	 * Independently chooses counts 1,q,1,1,p,1,p and positions for five passes.
	 *
	 * @param witness the exported witness
	 * @param rules the original input rules
	 * @param constructor whether addition moves down through constructors
	 * @throws IOException if a term cannot be parsed
	 */
	private static void replay(DerivationWitness witness, List<RuleTrs> rules,
			boolean constructor) throws IOException {
		Term current = parse(witness.start());
		int p = 2;
		int q = 1;
		assertTrue(current.deepEquals(parse(state(p, q))));
		for (int pass = 0; pass < 5; pass++) {
			List<List<WitnessAction>> blocks = witness.loop();
			current = apply(current, rules, blocks.get(0).getFirst(), new Position());
			for (int i = 0; i < q; i++)
				current = apply(current, rules, blocks.get(1).getFirst(), new Position(0));
			current = apply(current, rules, blocks.get(2).getFirst(), new Position(0));
			assertEquals("ok", current.get(0).toString());
			current = apply(current, rules, blocks.get(3).getFirst(), new Position(1));
			for (int i = 0; i < p; i++)
				current = apply(current, rules, blocks.get(4).getFirst(), nested(i));
			current = apply(current, rules, blocks.get(5).getFirst(), nested(p));
			for (int i = p - 1; i >= 0; i--)
				current = addTwo(current, rules, blocks.get(6), nested(i), constructor);
			p *= 2;
			q++;
			assertTrue(p > q);
			assertTrue(current.deepEquals(parse(state(p, q))), "pass " + pass + ": " + current);
		}
		assertEquals(64, p);
		assertEquals(6, q);
	}

	/**
	 * Applies the final three-action block to one innermost addition of two.
	 *
	 * @param current the source term
	 * @param rules the original rules
	 * @param block the three addition actions
	 * @param position the addition's initial position
	 * @param constructor whether recursion descends below a new constructor
	 * @return the resulting term
	 */
	private static Term addTwo(Term current, List<RuleTrs> rules, List<WitnessAction> block,
			Position position, boolean constructor) {
		assertEquals(3, block.size());
		for (int i = 0; i < 2; i++) {
			current = apply(current, rules, block.get(i), position);
			if (constructor) position = position.addLast(0);
		}
		return apply(current, rules, block.get(2), position);
	}

	/**
	 * Applies an exported action at a precise position selected for this test.
	 *
	 * @param source the source term
	 * @param rules the original rules
	 * @param action the exported action
	 * @param position the chosen internal position
	 * @return the rewritten term
	 */
	private static Term apply(Term source, List<RuleTrs> rules, WitnessAction action, Position position) {
		assertTrue(action.position().equals("any") ||
				action.position().equals(WitnessAction.formatPosition(position)));
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(source.get(position), substitution));
		return source.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Locates a call nested inside the second argument of the outer state.
	 *
	 * @param depth the number of nested second-argument calls
	 * @return the internal position
	 */
	private static Position nested(int depth) {
		Position position = new Position(1);
		for (int i = 0; i < depth; i++) position = position.addLast(1);
		return position;
	}

	/**
	 * Renders a boundary state independently of the producing proof.
	 *
	 * @param p the first counter
	 * @param q the second counter
	 * @return the expected ground term text
	 */
	private static String state(int p, int q) {
		return "g(ok," + "next(".repeat(p) + "zero" + ")".repeat(p) + "," +
				"next(".repeat(q) + "zero" + ")".repeat(q) + ")";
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
	 * Parses renamed schema rules with an unrelated first rule and fresh variables.
	 *
	 * @param constructor whether addition puts its constructor outside the call
	 * @return the original rules in canonical input order
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> rules(boolean constructor) throws IOException {
		List<String> texts = List.of("unused(c) -> c",
				"g(ok,X,Y) -> g(greater(X,Y),twice(X),next(Y))",
				"greater(next(X),zero) -> ok", "greater(next(X),next(Y)) -> greater(X,Y)",
				"twice(X) -> mult(X,next(next(zero)))", "mult(zero,Y) -> zero",
				"mult(next(X),Y) -> add(Y,mult(X,Y))", "add(zero,Y) -> Y",
				constructor ? "add(next(X),Y) -> next(add(X,Y))" : "add(next(X),Y) -> add(X,next(Y))");
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}
}
