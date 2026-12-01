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

package fr.univreunion.nti.program.lp.binaryunfolding;

import static org.junit.jupiter.api.Assertions.*;
import java.io.IOException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import org.junit.jupiter.api.Test;
import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.lp.*;
import fr.univreunion.nti.program.lp.argument.ArgumentModeLp;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/** Validates recurrent blocks by independent leftmost SLD execution. */
class RecurrentPairLpWitnessTest {
	@Test
	void exportsTheExistingNonlinearListExampleThroughTheRealUnfolder() throws Exception {
		var resource = getClass().getClassLoader().getResource("examples/TC23/payet-nonloop-1_3.pl");
		assertNotNull(resource);
		Lp lp = (Lp) fr.univreunion.nti.parse.ProgramFactory.parse(java.nio.file.Path.of(resource.toURI()).toString());
		RecurrentPairLp pair = RecurrentPairLpFinder.findFirstComplete(lp, 5);
		assertNotNull(pair);
		DerivationWitness witness = argument(pair, lp).getWitness(lp).orElseThrow();
		assertEquals("p([],[])", witness.start());
		assertEquals(2, witness.loop().size());
		List<RuleLp> rules = new ArrayList<>();
		lp.forEach(rules::add);
		List<Function> goals = List.of(atom(witness.start()));
		String nested = "[]";
		for (int n = 1; n <= 4; n++) {
			goals = execute(goals, rules, witness.loop().get(0));
			for (int i = 0; i < n; i++) goals = execute(goals, rules, witness.loop().get(1));
			nested = "g(%s,h(0),%s)".formatted(nested, nested);
			assertEquals("p(" + nested + ",[])", goals.getFirst().toString());
		}
	}

	@Test
	void exportsBothOrientationsAndReplaysGrowingRepetitions() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,s(Y)) :- p(X,Y)."), rule("p(X,0) :- p(s(X),s(X))."));
		Lp lp = program(rules);
		BinaryRuleLp first = direct(rules.get(0));
		BinaryRuleLp second = direct(rules.get(1));
		for (RecurrentPairLp pair : List.of(pair(first, second), pair(second, first))) {
			String before = pair.toString();
			DerivationWitness witness = argument(pair, lp).getWitness(lp).orElseThrow();
			assertEquals("p(0,0)", witness.start());
			assertTrue(witness.stem().isEmpty());
			assertEquals("root", witness.loopPrefix());
			assertEquals(List.of(actions(2), actions(1)), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 1; n <= 8; n++) {
				goals = execute(goals, rules, witness.loop().get(0));
				for (int i = 0; i < n; i++) goals = execute(goals, rules, witness.loop().get(1));
				assertEquals("p(" + nested(n) + ",0)", goals.getFirst().toString());
				assertEquals(1, goals.size());
			}
			assertEquals(before, pair.toString());
			Lp reordered = program(List.of(rules.get(1), rules.get(0)));
			assertEquals(List.of(actions(1), actions(2)), argument(pair, lp).getWitness(reordered).orElseThrow().loop());
		}
	}

	@Test
	void permitsZeroRepetitionsOfTheSecondBlock() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,s(Y)) :- p(s(X),Y)."), rule("p(X,0) :- p(s(X),X)."));
		Lp lp = program(rules);
		DerivationWitness witness = argument(pair(direct(rules.get(0)), direct(rules.get(1))), lp)
				.getWitness(lp).orElseThrow();
		List<Function> goals = List.of(atom(witness.start()));
		int exponent = 0;
		for (int pass = 0; pass < 5; pass++) {
			goals = execute(goals, rules, witness.loop().get(0));
			for (int i = 0; i < exponent; i++) goals = execute(goals, rules, witness.loop().get(1));
			exponent = 2 * exponent + 1;
			assertEquals("p(" + nested(exponent) + ",0)", goals.getFirst().toString());
		}
	}

	@Test
	void exportsComposedOriginalChainsAndRejectsForeignIdentities() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,s(Y)) :- q(X,Y)."), rule("q(X,Y) :- p(X,Y)."),
				rule("p(X,0) :- p(s(X),s(X))."));
		BinaryRuleLp composed = (BinaryRuleLp) BinaryUnfoldingRuleApplicator.unfoldAtIndex(0, direct(rules.get(1)),
				direct(rules.get(0)), new ArrayList<>(), 0, 1).iterator().next();
		Lp lp = program(rules);
		RecurrentPairLp pair = pair(composed.deepCopy(), direct(rules.get(2)));
		DerivationWitness witness = argument(pair, lp).getWitness(lp).orElseThrow();
		assertEquals(List.of(actions(3), actions(1, 2)), witness.loop());
		List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.loop().get(0));
		goals = execute(goals, rules, witness.loop().get(1));
		assertEquals("p(s(0),0)", goals.getFirst().toString());
		Lp foreign = program(List.of(rules.get(0), rule(rules.get(1).toString()), rules.get(2)));
		assertThrows(IllegalArgumentException.class, () -> argument(pair, lp).getWitness(foreign));
	}

	@Test
	void preservesPrefixFactsAndAccumulatedSuffixesInRecurrentBlocks() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,s(Y)) :- ok(Y), p(X,Y), saved(Y)."),
				rule("p(X,0) :- p(s(X),s(X)), tail(X)."), rule("ok(X)."));
		BinaryRuleLp first = (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(rules.get(0),
				List.of(OriginalFactLp.fromOriginal(rules.get(2), 1)), 2).iterator().next();
		BinaryRuleLp second = (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(rules.get(1), List.of(), 1).iterator().next();
		Lp lp = program(rules);
		DerivationWitness witness = argument(pair(first, second), lp).getWitness(lp).orElseThrow();
		assertEquals(List.of(actions(2), actions(1, 3)), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 1; n <= 4; n++) {
			goals = execute(goals, rules, witness.loop().get(0));
			for (int i = 0; i < n; i++) goals = execute(goals, rules, witness.loop().get(1));
			assertEquals("p(" + nested(n) + ",0)", goals.getFirst().toString());
			assertEquals(1 + n + n * (n + 1) / 2, goals.size());
			assertEquals("tail(0)", goals.getLast().toString());
		}
	}

	@Test
	void rejectsIncompleteUnknownMutatedAndWrongModeProofs() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,s(Y)) :- p(X,Y)."), rule("p(X,0) :- p(s(X),s(X))."));
		Lp lp = program(rules);
		BinaryRuleLp first = direct(rules.get(0));
		BinaryRuleLp second = direct(rules.get(1));
		assertTrue(new RecurrentPairLp(second).getWitness(lp, lp.getMode(), atom("p(0,0)")).isEmpty());
		BinaryRuleLp unknown = new BinaryRuleLp(first.getHead(), first.getBody(0), 0);
		assertTrue(argument(pair(unknown, second), lp).getWitness(lp).isEmpty());
		RecurrentPairLp valid = pair(first, second);
		assertTrue(valid.getWitness(lp, lp.getMode(), atom("p(s(0),0)")).isEmpty());
		assertTrue(valid.getWitness(lp, new Mode(FunctionSymbol.intern("p", 2), List.of()), atom("p(0,0)")).isEmpty());
		Thread.currentThread().interrupt();
		try { assertTrue(argument(valid, lp).getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument(valid, lp).getWitness(lp).isPresent());
		assertTrue(first.getHead().unifyWith(atom("p(a,s(Y))")));
		assertTrue(argument(valid, lp).getWitness(lp).isEmpty());
	}

	private static RecurrentPairLp pair(BinaryRuleLp first, BinaryRuleLp second) {
		RecurrentPairLp pair = new RecurrentPairLp(second).add(first);
		assertTrue(pair.isComplete());
		return pair;
	}
	private static ArgumentModeLp argument(RecurrentPairLp pair, Lp lp) {
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
	}
	private static BinaryRuleLp direct(RuleLp rule) { return BinaryRuleLp.fromOriginal(rule, 0); }
	private static String nested(int n) { return "s(".repeat(n) + "0" + ")".repeat(n); }
	private static Lp program(List<RuleLp> rules) {
		return new Lp("recurrent", rules, new Mode(FunctionSymbol.intern("p", 2), List.of(0, 1)));
	}
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}
	private static Function atom(String text) throws IOException {
		return (Function) new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Executes original clauses with fresh variables and an explicit MGU applied
	 * to all pending goals. This helper does not use the export replay code.
	 *
	 * @param goals the initial goals
	 * @param rules the original clauses
	 * @param actions the witness actions
	 * @return the resulting goals
	 */
	private static List<Function> execute(List<Function> goals, List<RuleLp> rules, List<WitnessAction> actions) {
		List<Function> current = goals;
		for (WitnessAction action : actions) {
			assertEquals("1", action.position());
			RuleLp source = rules.get(action.ruleNumber() - 1);
			Map<Term, Term> copies = new HashMap<>();
			Function head = (Function) source.getHead().deepCopy(copies);
			List<Function> body = new ArrayList<>();
			for (int i = 0; i < source.getBodyLength(); i++) body.add((Function) source.getBody(i).deepCopy(copies));
			Map<Term, Term> goalCopies = new HashMap<>();
			List<Function> freshGoals = current.stream().map(g -> (Function) g.deepCopy(goalCopies)).toList();
			Substitution mgu = new Substitution();
			assertTrue(head.unifyWith(freshGoals.getFirst(), mgu));
			body.addAll(freshGoals.subList(1, freshGoals.size()));
			Map<Term, Term> resultCopies = new HashMap<>();
			current = body.stream().map(g -> (Function) g.apply(mgu).deepCopy(resultCopies)).toList();
		}
		return current;
	}

	/**
	 * Builds expected leftmost actions.
	 *
	 * @param numbers the one-based rule numbers
	 * @return the actions
	 */
	private static List<WitnessAction> actions(int... numbers) {
		List<WitnessAction> result = new ArrayList<>();
		for (int number : numbers) result.add(new WitnessAction(number, "1"));
		return result;
	}

}
