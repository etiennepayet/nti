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
import fr.univreunion.nti.program.lp.DerivedFactLp;
import fr.univreunion.nti.program.lp.FactPrefixRuleLp;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.ModeNonTerminationTracker;
import fr.univreunion.nti.program.lp.OriginalFactLp;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.SoP;
import fr.univreunion.nti.program.lp.UnfoldedRuleLp;
import fr.univreunion.nti.program.lp.argument.ArgumentModeLp;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Checks derived-fact histories, complete goal resolution and protection of
 * pending suffix goals. Concrete replay uses independent explicit MGUs.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class DerivedFactLpWitnessTest {
	/**
	 * Each loop resolves its prefix and accumulates the original suffix. The
	 * independent SLD execution checks every pending goal over several passes.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsCombinedPrefixesAndSuffixesWithOriginalAndDerivedFacts() throws IOException {
		RuleLp outer = rule("p(X) :- ok(X), p(s(X)), waiting(X).");
		for (List<RuleLp> rules : List.of(List.of(outer, rule("ok(X).")),
				List.of(outer, rule("ok(X) :- base(X)."), rule("base(X).")))) {
			Lp lp = program(rules);
			Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
					new ModeNonTerminationTracker(lp.getMode())).getProof();
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
			assertEquals("p(a)", witness.start());
			assertTrue(witness.stem().isEmpty());
			assertEquals("root", witness.loopPrefix());
			assertEquals(List.of(rules.size() == 2 ? actions(1, 2) : actions(1, 2, 3)), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 1; n <= 8; n++) {
				goals = execute(goals, rules, witness.loop().getFirst());
				List<String> expected = new ArrayList<>();
				expected.add("p(" + "s(".repeat(n) + "a" + ")".repeat(n) + ")");
				for (int i = n - 1; i >= 0; i--)
					expected.add("waiting(" + "s(".repeat(i) + "a" + ")".repeat(i) + ")");
				assertEquals(expected, goals.stream().map(Function::toString).toList());
			}
			assertEquals(before, proof.toString());
			assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		}
	}

	/**
	 * Repeated derived prefixes propagate their bindings to multiple suffix
	 * atoms. Composition, copies and reordering retain the same original actions.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesCombinedMacrosWithSharedSuffixVariables() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- move(X,Y), move(Y,Z), p(Z), saved(X,Y,Z), tail(Z)."),
				rule("move(A,B) :- base(A,B)."), rule("base(A,s(A))."));
		List<String> before = rules.stream().map(RuleLp::toString).toList();
		DerivedFactLp fact = derive(rules.get(1), List.of(original(rules.get(2))));
		BinaryRuleLp macro = macro(rules.getFirst(), fact);
		Lp lp = program(rules);
		for (BinaryRuleLp copy : List.of(macro, macro.deepCopy(), macro.deepCopy(9),
				(BinaryRuleLp) IdentityBinaryUnfolder.unfold(macro, 0, 4))) {
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(actions(1, 2, 3, 2, 3)), witness.loop());
			List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.loop().getFirst());
			assertEquals(List.of("p(s(s(a)))", "saved(a,s(a),s(s(a)))", "tail(s(s(a)))"),
					goals.stream().map(Function::toString).toList());
			Lp reordered = program(List.of(rules.get(2), rules.get(0), rules.get(1)));
			assertEquals(List.of(actions(2, 3, 1, 3, 1)), argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		BinaryRuleLp composed = (BinaryRuleLp) BinaryUnfoldingRuleApplicator.unfoldAtIndex(0, macro, macro,
				new ArrayList<>(), 0, macro.getIteration() + 1).iterator().next();
		DerivationWitness witness = argument(composed, lp).getWitness(lp).orElseThrow();
		assertEquals(List.of(actions(1, 2, 3, 2, 3, 1, 2, 3, 2, 3)), witness.loop());
		List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.loop().getFirst());
		assertEquals(List.of("p(s(s(s(s(a)))))", "saved(s(s(a)),s(s(s(a))),s(s(s(s(a)))))",
				"tail(s(s(s(s(a)))))", "saved(a,s(a),s(s(a)))", "tail(s(s(a)))"),
				goals.stream().map(Function::toString).toList());
		Lp foreign = program(List.of(rules.get(0), rules.get(1), rule("base(A,s(A)).")));
		assertThrows(IllegalArgumentException.class, () -> argument(macro, lp).getWitness(foreign));
		assertEquals(before, rules.stream().map(RuleLp::toString).toList());
	}

	/**
	 * Suffix annotations cannot skip an unresolved prefix, close an unfinished
	 * fact, or excuse a missing shared binding in a candidate binary macro.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsMalformedCombinedHistoriesAndForgedBindings() throws IOException {
		RuleLp outer = rule("p(X) :- ok(X), p(s(X)), waiting(X).");
		RuleLp fact = rule("ok(X).");
		BinaryRuleLp macro = macro(outer, original(fact));
		List<LpDerivationStep> steps = macro.getDerivationSteps().orElseThrow();
		assertNotNull(LpSldWitnessReplay.reconstructSteps(steps));
		assertNull(LpSldWitnessReplay.reconstructSteps(steps.subList(0, steps.size() - 1)));
		assertNull(LpSldWitnessReplay.reconstructSteps(List.of(steps.getFirst(), steps.getLast())));
		List<LpDerivationStep> wrongCount = new ArrayList<>(steps);
		wrongCount.set(wrongCount.size() - 1, new LpDerivationStep.DeferSuffix(2));
		assertNull(LpSldWitnessReplay.reconstructSteps(wrongCount));
		assertFalse(LpSldWitnessReplay.replaySteps(wrongCount, atom("p(a)")));
		List<LpDerivationStep> unfinished = new ArrayList<>(steps);
		unfinished.remove(LpDerivationStep.Boundary.END_FACT);
		assertNull(LpSldWitnessReplay.reconstructSteps(unfinished));
		List<LpDerivationStep> repeated = new ArrayList<>(steps);
		repeated.add(steps.getLast());
		assertNull(LpSldWitnessReplay.reconstructSteps(repeated));
		assertThrows(IllegalArgumentException.class, () -> new LpDerivationStep.DeferSuffix(0));
		assertThrows(IllegalArgumentException.class, () -> new LpDerivationStep.DeferSuffix(-1));
		RuleLp specialized = rule("ok(a).");
		BinaryRuleLp forged = FactPrefixRuleLp.fromOriginal(outer, 0)
				.afterFact(original(specialized), 0, 1).project(1, 2);
		Lp lp = program(List.of(outer, specialized));
		assertTrue(argument(forged, lp).getWitness(lp).isEmpty());
		UnfoldedRuleLp unknown = UnfoldedRuleLp.fact(fact.getHead(), 1);
		assertTrue(macro(outer, unknown).deepCopy().getDerivationSteps().isEmpty());
	}

	/**
	 * Resolving the continued atom while leaving a suffix cannot certify a
	 * derived fact, either alone or when reused as another clause's prefix.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsCombinedProjectionsUsedAsIncompleteFacts() throws IOException {
		RuleLp source = rule("ready(X) :- guard(X), ready(X), waiting(X).");
		RuleLp guard = rule("guard(X).");
		RuleLp closing = rule("ready(X).");
		BinaryRuleLp projected = macro(source, original(guard));
		DerivedFactLp incomplete = derive(projected, List.of(original(closing)));
		List<LpDerivationStep> steps = incomplete.getDerivationSteps().orElseThrow();
		assertNull(LpSldWitnessReplay.reconstructFact(steps));
		List<LpDerivationStep> stealing = new ArrayList<>(steps);
		stealing.add(new LpDerivationStep.Clause(rule("waiting(X).")));
		assertNull(LpSldWitnessReplay.reconstructFact(stealing));
		RuleLp outer = rule("p(X) :- ready(X), p(s(X)).");
		Lp lp = program(List.of(outer, source, guard, closing));
		assertTrue(argument(macro(outer, incomplete), lp).getWitness(lp).isEmpty());
	}

	/**
	 * Pending suffixes count against the shared replay budget, even with small
	 * active endpoints. Interruption leaves the retained history intact.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsCombinedSuffixAccumulationAndPreservesInterruption() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(X), waiting(X).");
		RuleLp fact = rule("ok(X).");
		BinaryRuleLp macro = macro(source, original(fact));
		List<LpDerivationStep> trace = macro.getDerivationSteps().orElseThrow();
		List<LpDerivationStep> repeated = new ArrayList<>();
		for (int i = 0; i < 2048; i++) repeated.addAll(trace);
		assertFalse(LpSldWitnessReplay.replaySteps(repeated, atom("p(a)")));
		Lp lp = program(List.of(source, fact));
		ArgumentModeLp argument = argument(macro, lp);
		Thread.currentThread().interrupt();
		try { assertTrue(argument.getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument.getWitness(lp).isPresent());
	}

	/**
	 * The real prover expands the derived fact into original clause numbers.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsTheProposedExampleWithoutChangingTheProof() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- ok(X), p(s(X))."), rule("ok(X) :- base(X)."), rule("base(X)."));
		Lp lp = program(rules);
		Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertTrue(witness.stem().isEmpty());
		assertEquals(List.of(actions(1, 2, 3)), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 1; n <= 8; n++) {
			goals = execute(goals, rules, witness.loop().getFirst());
			assertEquals(1, goals.size());
			assertEquals("p(" + "s(".repeat(n) + "a" + ")".repeat(n) + ")", goals.getFirst().toString());
		}
		assertEquals(before, proof.toString());
		assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
	}

	/**
	 * A fact with several body atoms resolves nested derived facts, specializing
	 * its generic head and the caller's remaining goal through shared variables.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void reconstructsNestedMultiBodyFactsAndPreservesCopies() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- ready(X,Y), p(Y)."),
				rule("ready(X,Y) :- left(X,Z), right(Z,Y)."), rule("left(X,Y) :- base(X,Y)."),
				rule("base(X,s(X))."), rule("right(X,Y) :- finish(X,Y)."), rule("finish(X,s(X))."));
		List<String> originalText = rules.stream().map(RuleLp::toString).toList();
		DerivedFactLp left = derive(rules.get(2), List.of(original(rules.get(3))));
		DerivedFactLp right = derive(rules.get(4), List.of(original(rules.get(5))));
		DerivedFactLp ready = derive(rules.get(1), List.of(left, right));
		assertEquals("ready(_0,s(s(_0)))", ready.getHead().toString());
		assertEquals(List.of(rules.get(1), rules.get(2), rules.get(3), rules.get(4), rules.get(5)),
				ready.getOriginalClauseSequence().orElseThrow());
		for (DerivedFactLp copy : List.of(ready, ready.deepCopy(), ready.deepCopy(9),
				(DerivedFactLp) RuleLpBinaryUnfolder.unfold(ready, List.of(), 1).iterator().next())) {
			Function reconstructed = LpSldWitnessReplay.reconstructFact(copy.getDerivationSteps().orElseThrow());
			assertNotNull(reconstructed);
			assertTrue(reconstructed.isVariantOf(copy.getHead()));
			BinaryRuleLp macro = macro(rules.getFirst(), copy);
			assertEquals("p(_0) :- p(s(s(_0)))", macro.toString());
			Lp lp = program(rules);
			DerivationWitness witness = argument(macro, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(actions(1, 2, 3, 4, 5, 6)), witness.loop());
			assertEquals("p(s(s(a)))", execute(List.of(atom(witness.start())), rules,
					witness.loop().getFirst()).getFirst().toString());
		}
		assertEquals(originalText, rules.stream().map(RuleLp::toString).toList());
	}

	/**
	 * Repeated uses of the same derived fact standardize all internal variables
	 * apart. Original identities remain stable when the input is reordered.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void repeatsAndRenumbersDerivedFactApplications() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- move(X,Y), move(Y,Z), p(Z)."),
				rule("move(A,B) :- step(A,B)."), rule("step(C,s(C))."));
		DerivedFactLp fact = derive(rules.get(1), List.of(original(rules.get(2))));
		BinaryRuleLp macro = macro(rules.getFirst(), fact);
		Lp lp = program(rules);
		ArgumentModeLp argument = argument(macro, lp);
		DerivationWitness witness = argument.getWitness(lp).orElseThrow();
		assertEquals(List.of(actions(1, 2, 3, 2, 3)), witness.loop());
		assertEquals("p(s(s(a)))", execute(List.of(atom(witness.start())), rules,
				witness.loop().getFirst()).getFirst().toString());
		Lp reordered = program(List.of(rules.get(2), rules.get(0), rules.get(1)));
		assertEquals(List.of(actions(2, 3, 1, 3, 1)), argument.getWitness(reordered).orElseThrow().loop());
		Lp foreign = program(List.of(rules.get(0), rules.get(1), rule("step(C,s(C)).")));
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * A scope must close only after the selected goal is completely resolved.
	 * It cannot select a waiting suffix even if that step leaves the same goal
	 * count and the complete macro would still have matching endpoints.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsIncompleteScopesAndConsumptionOfTheCallerSuffix() throws IOException {
		RuleLp outer = rule("p(X) :- guard(X), p(s(X)).");
		RuleLp guard = rule("guard(X) :- base(X).");
		RuleLp base = rule("base(X).");
		RuleLp suffix = rule("p(X) :- p(X).");
		LpDerivationStep begin = LpDerivationStep.Boundary.BEGIN_FACT;
		LpDerivationStep end = LpDerivationStep.Boundary.END_FACT;
		List<LpDerivationStep> valid = List.of(new LpDerivationStep.Clause(outer), begin,
				new LpDerivationStep.Clause(guard), begin, new LpDerivationStep.Clause(base), end, end);
		assertNotNull(LpSldWitnessReplay.reconstructSteps(valid));
		assertNull(LpSldWitnessReplay.reconstructSteps(valid.subList(0, valid.size() - 1)));
		assertNull(LpSldWitnessReplay.reconstructSteps(List.of(new LpDerivationStep.Clause(outer), begin,
				new LpDerivationStep.Clause(guard), end)));
		List<LpDerivationStep> stealing = new ArrayList<>(valid);
		stealing.add(stealing.size() - 1, new LpDerivationStep.Clause(suffix));
		assertNull(LpSldWitnessReplay.reconstructSteps(stealing));
		assertFalse(LpSldWitnessReplay.replaySteps(stealing, atom("p(a)")));
		List<LpDerivationStep> overclosed = new ArrayList<>(valid);
		overclosed.add(end);
		assertNull(LpSldWitnessReplay.reconstructSteps(overclosed));
		assertNull(LpSldWitnessReplay.reconstructFact(List.of(new LpDerivationStep.Clause(guard))));
		assertNotNull(LpSldWitnessReplay.reconstructFact(List.of(new LpDerivationStep.Clause(guard),
				begin, new LpDerivationStep.Clause(base), end)));
	}

	/**
	 * Missing provenance and forged closing facts cannot acquire a certificate
	 * through copying or later use as prefix facts.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsUntrackedAndForgedFactDerivations() throws IOException {
		RuleLp outer = rule("p(X) :- ok(X), p(s(X)).");
		RuleLp source = rule("ok(X) :- base(X).");
		RuleLp base = rule("base(X).");
		UnfoldedRuleLp unknown = UnfoldedRuleLp.fact(base.getHead(), 1);
		DerivedFactLp untracked = derive(source, List.of(unknown));
		assertTrue(untracked.getOriginalClauseSequence().isEmpty());
		assertTrue(untracked.deepCopy().getDerivationSteps().isEmpty());
		Lp lp = program(List.of(outer, source, base));
		assertTrue(argument(macro(outer, untracked), lp).getWitness(lp).isEmpty());
		RuleLp wrong = rule("wrong(X).");
		DerivedFactLp forged = DerivedFactLp.fromMatchedResolution(BinaryRuleLp.fromOriginal(source, 0), original(wrong), 2);
		Lp wrongLp = program(List.of(outer, source, wrong));
		assertTrue(argument(macro(outer, forged), wrongLp).getWitness(wrongLp).isEmpty());
		// A tracked first projection is not a complete fact derivation.
		RuleLp withSuffix = rule("ok(X) :- base(X), ignored(X).");
		BinaryRuleLp projection = (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(withSuffix, List.of(), 1).iterator().next();
		DerivedFactLp dropped = derive(projection, List.of(original(base)));
		assertNull(LpSldWitnessReplay.reconstructFact(dropped.getDerivationSteps().orElseThrow()));
		Lp suffixLp = program(List.of(outer, withSuffix, base));
		assertTrue(argument(macro(outer, dropped), suffixLp).getWitness(suffixLp).isEmpty());
	}

	/**
	 * Deep nested histories are expanded iteratively, and the total original
	 * action bound includes the outer clause and all nested fact derivations.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsNestedHistoriesAndPreservesInterruption() throws IOException {
		RuleLp outer = rule("p(X) :- h(X), p(X).");
		RuleLp recursive = rule("h(X) :- h(X).");
		RuleLp base = rule("h(X).");
		UnfoldedRuleLp fact = original(base);
		for (int i = 0; i < 4094; i++) fact = derive(recursive, List.of(fact));
		Lp lp = program(List.of(outer, recursive, base));
		BinaryRuleLp bounded = macro(outer, fact);
		ArgumentModeLp valid = argument(bounded, lp);
		assertEquals(4096, valid.getWitness(lp).orElseThrow().loop().getFirst().size());
		DerivedFactLp excessive = derive(recursive, List.of(fact));
		BinaryRuleLp unavailable = macro(outer, excessive);
		assertTrue(unavailable.getDerivationSteps().isEmpty());
		assertTrue(argument(unavailable, lp).getWitness(lp).isEmpty());
		Thread.currentThread().interrupt();
		try {
			assertTrue(excessive.getDerivationSteps().isEmpty());
			assertTrue(valid.getWitness(lp).isEmpty());
		} finally { assertTrue(Thread.interrupted()); }
		assertTrue(valid.getWitness(lp).isPresent());
		List<LpDerivationStep> tooManyActions = new ArrayList<>(
				Collections.nCopies(4096, new LpDerivationStep.Clause(recursive)));
		tooManyActions.add(new LpDerivationStep.Clause(base));
		assertNull(LpSldWitnessReplay.reconstructFact(tooManyActions));
		assertNull(LpSldWitnessReplay.reconstructFact(Collections.nCopies(12289,
				LpDerivationStep.Boundary.BEGIN_FACT)));
	}

	/**
	 * Derives a fact through the production unfolding operator.
	 *
	 * @param source the rule whose entire body must be resolved
	 * @param facts the available facts
	 * @return the derived fact
	 */
	private static DerivedFactLp derive(RuleLp source, List<? extends UnfoldedRuleLp> facts) {
		int iteration = facts.stream().mapToInt(UnfoldedRuleLp::getIteration).max().orElse(0) + 1;
		return (DerivedFactLp) RuleLpBinaryUnfolder.unfold(source, new ArrayList<>(facts), iteration).stream()
				.filter(RuleLp::isFact).findFirst().orElseThrow();
	}

	/**
	 * Resolves all prefix occurrences using the given tracked or untracked fact.
	 *
	 * @param source the outer multi-body rule
	 * @param fact the available prefix fact
	 * @return its recursive binary projection
	 */
	private static BinaryRuleLp macro(RuleLp source, UnfoldedRuleLp fact) {
		return (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(source, List.of(fact), fact.getIteration() + 1).stream()
				.filter(r -> r instanceof BinaryRuleLp binary && binary.getBodyPredicateSymbol() == source.getHead().getRootSymbol())
				.findFirst().orElseThrow();
	}

	/**
	 * Builds the argument justified by the macro's unit DN criterion.
	 *
	 * @param macro the recursive macro
	 * @param lp the original input and mode
	 * @return its mode argument
	 */
	private static ArgumentModeLp argument(BinaryRuleLp macro, Lp lp) {
		LoopingPair pair = new LoopingPair(List.of(macro), new SoP(List.of(macro)));
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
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

	/**
	 * Lifts an input fact with its original identity.
	 *
	 * @param fact the original fact
	 * @return its first unfolding variant
	 */
	private static OriginalFactLp original(RuleLp fact) {
		return OriginalFactLp.fromOriginal(fact, 1);
	}

	/**
	 * Builds a p/1 input-mode program.
	 *
	 * @param rules the original clauses
	 * @return the input program
	 */
	private static Lp program(List<RuleLp> rules) {
		return new Lp("derived-facts", rules, new Mode(FunctionSymbol.intern("p", 1), List.of(0)));
	}

	/**
	 * Parses a clause in its own variable scope.
	 *
	 * @param text the clause text
	 * @return the parsed clause
	 * @throws IOException if parsing fails
	 */
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}

	/**
	 * Parses an atom in its own variable scope.
	 *
	 * @param text the atom text
	 * @return the parsed atom
	 * @throws IOException if parsing fails
	 */
	private static Function atom(String text) throws IOException {
		return (Function) new ParserString().parseTerm(text, new HashMap<>());
	}
}
