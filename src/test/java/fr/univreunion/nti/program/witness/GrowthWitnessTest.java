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
import java.util.function.IntFunction;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.ProofTechnique;
import fr.univreunion.nti.program.trs.prooftech.TechListGrowth;
import fr.univreunion.nti.program.trs.prooftech.TechUnaryShuttleGrowth;
import fr.univreunion.nti.program.trs.prooftech.TechUnarySwapDecrementGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Replays growth witnesses independently of their sampled proof traces.
 * Finite replay checks exports; the matched schemas justify infinite validity.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class GrowthWitnessTest {
	/**
	 * Replays the two increasing counter traversals of each swap phase.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void swapDecrementUsesGrowingTransferAndDecrementCounts() throws IOException {
		check(new TechUnarySwapDecrementGrowth(),
				k -> new int[] { 1, k + 1, 1, k + 1, 1 },
				k -> "f(tt," + unary("s", "z", k + 1) + ")",
				"f(tt,X) -> f(swap(X,z),s(X))",
				"swap(s(X),Y) -> swap(X,s(Y))",
				"swap(z,s(Y)) -> decr(s(Y))",
				"decr(s(Y)) -> decr(Y)", "decr(z) -> tt");
	}

	/**
	 * Checks the rotated shuttle boundary, including its mandatory first block.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void shuttleStartsWithTheSwitchAndReturnsToAnEmptyRightCounter() throws IOException {
		check(new TechUnaryShuttleGrowth(),
				k -> new int[] { 1, 2 * k + 1, 1, 2 * k + 2 },
				k -> "r(" + unary("a", "b", 2 * k + 1) + ",b)",
				"r(X,a(Y)) -> r(a(X),Y)", "r(X,b) -> l(X,a(b))",
				"l(a(X),Y) -> l(X,a(Y))", "l(b,X) -> r(a(b),X)");
	}

	/**
	 * Checks both direct extensions and the zero-length initial traversal.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void directListsSupportConstantHeadsAndDuplicatedTails() throws IOException {
		for (boolean duplicate : List.of(false, true))
			check(new TechListGrowth(), k -> new int[] { 1, k, 1 },
					k -> "f(tt," + list("cons", "nil", "tt", duplicate, k) + ")",
					"f(tt,X) -> f(isList(X),cons(" + (duplicate ? "X" : "tt") + ",X))",
					"isList(cons(H,T)) -> isList(T)", "isList(nil) -> tt");
	}

	/**
	 * Checks renamed guarded schemas, including a head depending on the old list.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void guardedListsKeepTheElementAndCheckTheOldList() throws IOException {
		for (boolean duplicate : List.of(false, true))
			check(new TechListGrowth(), k -> new int[] { 1, k, 1 },
					k -> "g(ok,zero," + list("node", "empty", "zero", duplicate, k) + ")",
					"g(ok,N,XS) -> g(both(nat(N),list(XS)),N,node(" +
							(duplicate ? "XS" : "N") + ",XS))",
					"list(node(H,T)) -> list(T)", "list(empty) -> ok",
					"nat(zero) -> ok", "both(ok,ok) -> ok");
	}

	/**
	 * Checks nested evaluator positions after substitution of growing lists.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void evaluatorPathsAreLiftedIntoTheSecondArgument() throws IOException {
		check(new TechListGrowth(), k -> new int[] { 1, k, 1 },
				k -> "g(ok," + list("cell", "empty", "a", false, k) + ")",
				"g(ok,XS) -> g(list(XS),cat(cell(a,empty),XS))",
				"list(empty) -> ok", "list(cell(H,T)) -> list(T)",
				"cat(empty,Y) -> Y", "cat(cell(H,T),Y) -> cell(H,cat(T,Y))");
	}

	/**
	 * Checks that an empty symbolic evaluator path still yields a nonempty block.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void evaluatorMayAlreadyBeAnExtendedList() throws IOException {
		check(new TechListGrowth(), k -> new int[] { 1, k, 1 },
				k -> "g(ok," + list("cell", "empty", "a", false, k) + ")",
				"g(ok,XS) -> g(list(XS),cell(a,XS))",
				"list(empty) -> ok", "list(cell(H,T)) -> list(T)");
	}

	/**
	 * Checks interleaved length traversals with and without evaluator steps.
	 *
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	@Test
	void lengthGuardsUseFixedPositionsAtEveryListLength() throws IOException {
		for (String evaluator : List.of("cat(node(value,empty),XS)", "node(value,XS)"))
			check(new TechListGrowth(), k -> new int[] { 1, k, 1 },
					k -> "g(ok," + list("node", "empty", "value", false, k) + ")",
					"g(ok,XS) -> g(same(next(size(XS)),size(node(mark,XS)))," + evaluator + ")",
					"size(empty) -> zero", "size(node(H,T)) -> next(size(T))",
					"same(zero,zero) -> ok", "same(next(X),next(Y)) -> same(X,Y)",
					"cat(empty,Y) -> Y", "cat(node(H,T),Y) -> node(H,cat(T,Y))");
	}

	/**
	 * Checks that modular block shuttles now export their residue-selected switches.
	 *
	 * @throws IOException if test rules cannot be parsed
	 */
	@Test
	void blockShuttlesExportResidueSelectedSwitches() throws IOException {
		List<String> texts = List.of("step(left(X)) -> left(step(X))",
				"right(step(step(X))) -> step(step(step(right(X))))",
				"wall(left(X)) -> wall(right(step(X)))",
				"right(wall(X)) -> left(wall(X))",
				"right(step(wall(X))) -> left(step(wall(X)))");
		Trs trs = new Trs("block shuttle", parseRules(texts), "FULL");
		Proof proof = new TechUnaryShuttleGrowth().run(trs, new AnalysisContext(false, null));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		DerivationWitness witness = proof.getArgument().getWitness(trs).orElseThrow();
		assertEquals(List.of(3, 2, 5, 4, 1), witness.loop().stream()
				.map(block -> block.getFirst().ruleNumber()).toList());
	}

	/**
	 * Replays eight passes and checks the invariant at every boundary.
	 * Both original and reversed input orders include an unrelated rule so
	 * that replay also checks original-rule numbering. Counts are chosen
	 * independently of the producer's sampled first phase.
	 *
	 * @param technique the proof technique to run
	 * @param counts the repetition counts at each zero-based pass
	 * @param state the expected term after the given number of passes
	 * @param texts the rules defining the schema
	 * @throws IOException if test terms or rules cannot be parsed
	 */
	private static void check(ProofTechnique technique, IntFunction<int[]> counts,
			IntFunction<String> state, String... texts) throws IOException {
		for (boolean reverse : List.of(false, true)) {
			List<String> ordered = new ArrayList<>(List.of(texts));
			ordered.addFirst("unused(dummy) -> dummy");
			if (reverse) Collections.reverse(ordered);
			List<RuleTrs> rules = parseRules(ordered);
			Trs trs = new Trs("growth witness", rules, "FULL");
			Proof proof = technique.run(trs, new AnalysisContext(false, null));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			DerivationWitness witness = proof.getArgument().getWitness(trs).orElseThrow();
			assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
			assertEquals("root", witness.loopPrefix());
			assertTrue(witness.stem().isEmpty());
			ParserString parser = new ParserString();
			Term current = parser.parseTerm(witness.start(), new HashMap<>());
			assertTrue(current.deepEquals(parser.parseTerm(state.apply(0), new HashMap<>())));
			for (int pass = 0; pass < 8; pass++) {
				int[] repetitions = counts.apply(pass);
				assertEquals(repetitions.length, witness.loop().size());
				assertTrue(repetitions[0] > 0);
				for (int block = 0; block < repetitions.length; block++) {
					assertFalse(witness.loop().get(block).isEmpty());
					assertTrue(repetitions[block] >= 0);
					for (int repeat = 0; repeat < repetitions[block]; repeat++)
						for (WitnessAction action : witness.loop().get(block))
							current = apply(current, rules, action);
				}
				Term expected = parser.parseTerm(state.apply(pass + 1), new HashMap<>());
				assertTrue(current.deepEquals(expected), "Unexpected state after pass " + pass + ": " + current);
			}
		}
	}

	/**
	 * Parses rules with separate variable scopes and preserved input order.
	 *
	 * @param texts the input rules
	 * @return the parsed rules
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> parseRules(List<String> texts) throws IOException {
		List<RuleTrs> rules = new ArrayList<>();
		ParserString parser = new ParserString();
		for (String text : texts)
			rules.add(parser.parseTrsRule(text, new HashMap<>()));
		return rules;
	}

	/**
	 * Applies a precise exported action to the current ground term.
	 *
	 * @param term the source term
	 * @param rules the original input rules
	 * @param action the exported rule number and position
	 * @return the result of rewriting at that position
	 */
	private static Term apply(Term term, List<RuleTrs> rules, WitnessAction action) {
		assertNotEquals("any", action.position());
		Position position = new Position();
		if (!action.position().equals("root"))
			for (String index : action.position().split("\\."))
				position = position.addLast(Integer.parseInt(index) - 1);
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(term.get(position), substitution),
				"Cannot apply " + action + " to " + term);
		Term result = term.replace(position, rule.getRight().apply(substitution));
		assertTrue(result.isGround());
		return result;
	}

	/**
	 * Constructs the expected unary counter without using the exported trace.
	 *
	 * @param successor the unary constructor
	 * @param zero the base constant
	 * @param count the counter value
	 * @return the printed unary term
	 */
	private static String unary(String successor, String zero, int count) {
		return (successor + "(").repeat(count) + zero + ")".repeat(count);
	}

	/**
	 * Constructs the expected list independently of the exported actions.
	 *
	 * @param constructor the binary list constructor
	 * @param empty the empty-list constant
	 * @param head the fixed head when the tail is not duplicated
	 * @param duplicate whether each new head is the preceding list
	 * @param length the number of constructors on the tail spine
	 * @return the printed list term
	 */
	private static String list(String constructor, String empty, String head,
			boolean duplicate, int length) {
		String result = empty;
		for (int i = 0; i < length; i++)
			result = constructor + "(" + (duplicate ? result : head) + "," + result + ")";
		return result;
	}
}
