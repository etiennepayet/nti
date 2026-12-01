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
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.ModeNonTerminationTracker;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.SoP;
import fr.univreunion.nti.program.lp.argument.ArgumentModeLp;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Checks first-atom projections against full leftmost SLD derivations, including
 * suffix accumulation, shared variables and strict completion of prefix facts.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class FirstProjectionLpWitnessTest {
	/**
	 * The real prover exports growth while each pass leaves another suffix.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsGrowthAndAccumulatesEverySuffix() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- p(s(X)), q(X)."));
		Lp lp = program(rules, true);
		Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertTrue(witness.stem().isEmpty());
		assertEquals(List.of(actions(1)), witness.loop());
		assertEquals("root", witness.loopPrefix());
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 1; n <= 8; n++) {
			goals = execute(goals, rules, witness.loop().getFirst());
			List<String> expected = new ArrayList<>();
			expected.add("p(" + nested(n) + ")");
			for (int i = n - 1; i >= 0; i--) expected.add("q(" + nested(i) + ")");
			assertEquals(expected, goals.stream().map(Function::toString).toList());
		}
		assertEquals(before, proof.toString());
		assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		assertEquals("p(_0) :- p(s(_0)), q(_0).", rules.getFirst().toString());
	}

	/**
	 * Composition specializes the original head and all pending suffixes using
	 * one variable map. Copies and identity lifts preserve the original leaves.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesProjectionsAndPreservesSharingAndIdentities() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(X), saved(X)."),
				rule("q(s(Y)) :- p(s(Y)), tail(Y)."));
		BinaryRuleLp macro = compose(project(rules.get(0)), project(rules.get(1)));
		Lp lp = program(rules, true);
		assertEquals("p(s(_0)) :- p(s(_0))", macro.toString());
		for (BinaryRuleLp copy : List.of(macro, macro.deepCopy(), macro.deepCopy(9),
				(BinaryRuleLp) IdentityBinaryUnfolder.unfold(macro, 0, 4))) {
			assertEquals(rules, copy.getOriginalClauseSequence().orElseThrow());
			assertTrue(copy.getDirectOriginalRule().isEmpty());
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(actions(1, 2)), witness.loop());
			List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.loop().getFirst());
			assertEquals(List.of("p(s(a))", "tail(a)", "saved(s(a))"),
					goals.stream().map(Function::toString).toList());
			Lp reordered = program(List.of(rules.get(1), rules.get(0)), true);
			assertEquals(List.of(actions(2, 1)), argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		Lp foreign = program(List.of(rule(rules.get(0).toString()), rules.get(1)), true);
		assertThrows(IllegalArgumentException.class, () -> argument(macro, lp).getWitness(foreign));
	}

	/**
	 * List-tail bindings must also reach suffixes accumulated in earlier passes.
	 * A ground instance is not an acceptable substitute for the DN query.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void carriesNongroundBindingsIntoEarlierSuffixes() throws IOException {
		RuleLp source = rule("p([H|T]) :- p(T), seen(T,H).");
		Lp lp = program(List.of(source), false);
		BinaryRuleLp macro = project(source);
		DerivationWitness witness = argument(macro, lp).getWitness(lp).orElseThrow();
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 1; n <= 5; n++) {
			goals = execute(goals, List.of(source), witness.loop().getFirst());
			assertEquals(n + 1, goals.size());
			assertSame(goals.getFirst().getChild(0), goals.get(1).getChild(0));
			if (n > 1) {
				assertTrue(goals.get(2).getChild(0) instanceof fr.univreunion.nti.term.PrologList);
				assertSame(goals.get(1).getChild(0), goals.get(2).getChild(0).get(1));
			}
		}
		LoopingPair pair = new LoopingPair(List.of(macro), new SoP(List.of(macro)));
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p([a])"), pair).getWitness(lp).isEmpty());
	}

	/**
	 * A projection annotation cannot hide a skipped prefix, resolve a deferred
	 * suffix, or turn an unfinished derivation into a fact.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsIncompleteAndInvalidProjectionTraces() throws IOException {
		RuleLp source = rule("p(X) :- q(X), waiting(X).");
		LpDerivationStep projected = new LpDerivationStep.Clause(source, true);
		assertNull(LpSldWitnessReplay.reconstructSteps(List.of(new LpDerivationStep.Clause(source))));
		assertNotNull(LpSldWitnessReplay.reconstructSteps(List.of(projected)));
		assertNull(LpSldWitnessReplay.reconstructFact(List.of(projected)));
		RuleLp fact = rule("q(X).");
		RuleLp waiting = rule("waiting(X).");
		assertNull(LpSldWitnessReplay.reconstructFact(List.of(projected, new LpDerivationStep.Clause(fact),
				new LpDerivationStep.Clause(waiting))));
		assertFalse(LpSldWitnessReplay.replaySteps(List.of(new LpDerivationStep.Clause(fact, true)), atom("q(a)")));
		assertNull(LpSldWitnessReplay.reconstructSteps(List.of(new LpDerivationStep.Clause(fact, true))));
		assertNull(LpSldWitnessReplay.reconstructSteps(List.of(new LpDerivationStep.Clause(rule("outer(X) :- p(X), last(X).")),
				LpDerivationStep.Boundary.BEGIN_FACT, projected, new LpDerivationStep.Clause(fact),
				LpDerivationStep.Boundary.END_FACT)));
		assertFalse(LpSldWitnessReplay.replaySteps(List.of(new LpDerivationStep.Clause(rule("outer(X) :- p(X), last(X).")),
				projected), atom("outer(a)")));
	}

	/**
	 * Projection metadata does not authorize fabricated endpoints or missing
	 * ancestry. Both endpoints must agree under the same variable renaming.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsForgedSharingAndUntrackedProjectionCopies() throws IOException {
		RuleLp source = rule("p(X,Y) :- p(X,Y), saved(X,Y).");
		Lp lp = new Lp("sharing", List.of(source), new Mode(FunctionSymbol.intern("p", 2), List.of()));
		BinaryRuleLp macro = project(source);
		BinaryRuleLp altered = macro.deepCopy();
		Substitution swap = new Substitution();
		swap.addReplace((Variable) altered.getHead().get(0), altered.getHead().get(1));
		swap.addReplace((Variable) altered.getHead().get(1), altered.getHead().get(0));
		altered.getBody(0).applyInPlace(swap);
		assertTrue(argument(altered, lp).getWitness(lp).isEmpty());
		BinaryRuleLp specialized = macro.deepCopy();
		assertTrue(specialized.getHead().unifyWith(atom("p(a,a)")));
		assertTrue(argument(specialized, lp).getWitness(lp).isEmpty());
		BinaryRuleLp unknown = new BinaryRuleLp(macro.getHead(), macro.getBody(0), 0);
		assertTrue(argument(unknown.deepCopy(), lp).getWitness(lp).isEmpty());
		assertTrue(argument(macro, lp).getWitness(lp).isPresent());
	}

	/**
	 * The full accumulated suffix shares the node budget even when the active
	 * goal stays small. Interruption leaves retained histories usable.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsPendingSuffixesAndPreservesInterruption() throws IOException {
		RuleLp source = rule("p(X) :- p(X), saved(X).");
		BinaryRuleLp macro = project(source);
		List<LpDerivationStep> steps = macro.getDerivationSteps().orElseThrow();
		assertTrue(LpSldWitnessReplay.replaySteps(Collections.nCopies(10, steps.getFirst()), atom("p(a)")));
		assertFalse(LpSldWitnessReplay.replaySteps(Collections.nCopies(2048, steps.getFirst()), atom("p(a)")));
		Lp lp = program(List.of(source), true);
		ArgumentModeLp argument = argument(macro, lp);
		Thread.currentThread().interrupt();
		try { assertTrue(argument.getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument.getWitness(lp).isPresent());
	}

	/** Returns the concrete term with n nested successors. */
	private static String nested(int n) { return "s(".repeat(n) + "a" + ")".repeat(n); }

	/** Obtains the first-atom projection through the production unfolder. */
	private static BinaryRuleLp project(RuleLp source) {
		return (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(source, List.of(), 1).iterator().next();
	}

	/** Composes fresh variants through production semantic unfolding. */
	private static BinaryRuleLp compose(BinaryRuleLp first, BinaryRuleLp second) {
		return (BinaryRuleLp) BinaryUnfoldingRuleApplicator.unfoldAtIndex(0, second, first,
				new ArrayList<>(), 0, Math.max(first.getIteration(), second.getIteration()) + 1).iterator().next();
	}

	/** Builds the argument independently justified by the macro's DN criterion. */
	private static ArgumentModeLp argument(BinaryRuleLp macro, Lp lp) {
		LoopingPair pair = new LoopingPair(List.of(macro), new SoP(List.of(macro)));
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
	}

	/** Builds a p/1 program in input or output mode. */
	private static Lp program(List<RuleLp> rules, boolean ground) {
		return new Lp("first-projections", rules, new Mode(FunctionSymbol.intern("p", 1), ground ? List.of(0) : List.of()));
	}

	/** Parses an original clause with its own variables. */
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}

	/** Parses a query with its own variables. */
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
