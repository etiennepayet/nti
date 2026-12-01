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
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.FactPrefixRuleLp;
import fr.univreunion.nti.program.lp.Lp;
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
 * Tests original-fact prefixes and actual leftmost SLD goal lists, including
 * substitutions shared with pending goals and the initial macro head.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class FactPrefixLpWitnessTest {
	/**
	 * The binary prover retains both the clause expansion and original fact.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsGuardedGrowthAndReplaysGoalLists() throws IOException {
		List<RuleLp> rules = List.of(rule("unused(a)."), rule("p(X) :- ok(X), p(s(X))."), rule("ok(X)."));
		Lp lp = program(rules, true);
		Proof proof = prove(lp);
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertTrue(witness.stem().isEmpty());
		assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(3, "1"))), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 1; n <= 6; n++) {
			goals = step(goals, rules.get(1));
			assertEquals(2, goals.size());
			goals = step(goals, rules.get(2));
			assertEquals(1, goals.size());
			assertEquals("p(" + "s(".repeat(n) + "a" + ")".repeat(n) + ")", goals.getFirst().toString());
		}
		assertEquals(before, proof.toString());
		assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		assertEquals("p(_0) :- ok(_0), p(s(_0)).", rules.get(1).toString());
		assertEquals("ok(_0).", rules.get(2).toString());
	}

	/**
	 * Facts specialize the initial head and bind variables shared by later
	 * prefix goals and the final call. Copies and renumbering preserve identities.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void propagatesBindingsThroughSeveralFactsAndBothEndpoints() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- link(X,Y), same(Y,Z), p(Z)."),
				rule("link(s(T),s(s(T)))."), rule("same(U,U)."));
		BinaryRuleLp macro = macro(rules.getFirst(), rules.subList(1, 3));
		assertEquals("p(s(_0)) :- p(s(s(_0)))", macro.toString());
		Lp lp = program(rules, true);
		for (BinaryRuleLp copy : List.of(macro, macro.deepCopy(), macro.deepCopy(8),
				(BinaryRuleLp) IdentityBinaryUnfolder.unfold(macro, 0, 3))) {
			assertEquals(rules, copy.getOriginalClauseSequence().orElseThrow());
			assertTrue(copy.getDirectOriginalRule().isEmpty());
			ArgumentModeLp argument = argument(copy, lp);
			DerivationWitness witness = argument.getWitness(lp).orElseThrow();
			assertEquals("p(s(a))", witness.start());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 0; n < 4; n++) goals = execute(goals, rules, witness.loop().getFirst());
			assertEquals("p(s(s(s(s(s(a))))))", goals.getFirst().toString());
			List<RuleLp> reversed = List.of(rules.get(2), rules.get(1), rules.get(0));
			DerivationWitness renumbered = argument.getWitness(program(reversed, true)).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(3, "1"), new WitnessAction(2, "1"),
					new WitnessAction(1, "1"))), renumbered.loop());
		}
	}

	/**
	 * Each repeated use of one fact gets fresh variables rather than sharing
	 * them across resolutions, which would create an occurs-check failure.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void reusesFactsWithFreshVariablesAndPreservesFactCopies() throws IOException {
		RuleLp source = rule("p(X) :- step(X,Y), step(Y,Z), p(Z).");
		RuleLp fact = rule("step(A,s(A)).");
		OriginalFactLp lifted = OriginalFactLp.fromOriginal(fact, 1);
		assertSame(fact, lifted.deepCopy().getOriginalFact());
		assertSame(fact, lifted.deepCopy(9).getOriginalFact());
		BinaryRuleLp macro = macro(source, List.of(fact));
		assertEquals(List.of(source, fact, fact), macro.getOriginalClauseSequence().orElseThrow());
		assertEquals("p(_0) :- p(s(s(_0)))", macro.toString());
		List<RuleLp> rules = List.of(source, fact);
		Lp lp = program(rules, true);
		DerivationWitness witness = argument(macro, lp).getWitness(lp).orElseThrow();
		List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.loop().getFirst());
		assertEquals("p(s(s(a)))", goals.getFirst().toString());
	}

	/**
	 * Semantic composition at the final atom preserves variables shared by the
	 * fact-prefix head and the unified continuation. Entry stems work as well.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesTheFinalCallAndExportsAnEntryStem() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), q(X).");
		RuleLp fact = rule("ok(X).");
		RuleLp continuation = rule("q(s(Y)) :- p(s(s(Y))).");
		BinaryRuleLp macro = RuleLpBinaryUnfolder.unfold(source,
				List.of(OriginalFactLp.fromOriginal(fact, 1), BinaryRuleLp.fromOriginal(continuation, 1)), 2)
				.stream().filter(r -> r instanceof BinaryRuleLp binary &&
						binary.getBodyPredicateSymbol() == source.getHead().getRootSymbol())
				.map(r -> (BinaryRuleLp) r).findFirst().orElseThrow();
		assertEquals("p(s(_0)) :- p(s(s(_0)))", macro.toString());
		assertEquals(List.of(source, fact, continuation), macro.getOriginalClauseSequence().orElseThrow());
		Lp lp = program(List.of(source, fact, continuation), true);
		assertTrue(argument(macro, lp).getWitness(lp).isPresent());
		RuleLp entry = rule("entry(X) :- p(s(X)).");
		List<RuleLp> rules = List.of(entry, source, fact, continuation);
		Lp withEntry = new Lp("entry", rules, new Mode(entry.getHead().getRootSymbol(), List.of()));
		LoopingPair pair = pair(macro).add(BinaryRuleLp.fromOriginal(entry, 1));
		DerivationWitness witness = new ArgumentModeLp(withEntry.getMode(),
				pair.provesNonTerminationOf(withEntry.getMode()), pair).getWitness(withEntry).orElseThrow();
		assertEquals(List.of(new WitnessAction(1, "1")), witness.stem());
		List<Function> goals = execute(List.of(atom(witness.start())), rules, witness.stem());
		for (int n = 0; n < 3; n++) goals = execute(goals, rules, witness.loop().getFirst());
		assertEquals(1, goals.size());
	}

	/**
	 * Lists, body-only variables and nonground starts remain valid. A ground
	 * list cannot replace the justified query for recursive list descent.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsNongroundListsAndBodyVariables() throws IOException {
		List<RuleLp> rules = List.of(rule("p([H|T]) :- ok(H), p(T)."), rule("ok(X)."));
		Lp lp = program(rules, false);
		BinaryRuleLp macro = macro(rules.getFirst(), rules.subList(1, 2));
		DerivationWitness witness = argument(macro, lp).getWitness(lp).orElseThrow();
		assertEquals("p([_0|_1])", witness.start());
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 0; n < 5; n++) goals = execute(goals, rules, witness.loop().getFirst());
		assertEquals("p(_0)", goals.getFirst().toString());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p([a])"), pair(macro)).getWitness(lp).isEmpty());
		List<RuleLp> freshRules = List.of(rule("p(X) :- fresh(Y), p(Y)."), rule("fresh([H|T])."));
		Lp freshLp = program(freshRules, true);
		DerivationWitness fresh = argument(macro(freshRules.getFirst(), freshRules.subList(1, 2)), freshLp)
				.getWitness(freshLp).orElseThrow();
		assertFalse(execute(List.of(atom(fresh.start())), freshRules, fresh.loop().getFirst()).getFirst().isGround());
	}

	/**
	 * A derived fact retains its complete original derivation without becoming
	 * a direct input fact. Binary copies preserve the resulting history.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void preservesDerivedFactHistories() throws IOException, InterruptedException {
		List<RuleLp> rules = List.of(rule("p(X) :- ok(X), p(s(X))."), rule("ok(X) :- base(X)."), rule("base(X)."));
		LpBinaryUnfolder unfolder = new LpBinaryUnfolder(rules);
		unfolder.unfoldNext(1);
		List<UnfoldedRuleLp> second = unfolder.unfoldNext(2);
		UnfoldedRuleLp derived = second.stream().filter(RuleLp::isFact).findFirst().orElseThrow();
		assertFalse(derived instanceof OriginalFactLp);
		assertFalse(RuleLpBinaryUnfolder.unfold(derived, List.of(), 1).iterator().next() instanceof OriginalFactLp);
		Lp lp = program(rules, true);
		int checked = 0;
		for (UnfoldedRuleLp result : unfolder.unfoldNext(3)) {
			if (result instanceof BinaryRuleLp binary && binary.getHeadPredicateSymbol() == lp.getMode().getPredSymbol() &&
					binary.getBodyPredicateSymbol() == lp.getMode().getPredSymbol()) {
				assertEquals(rules, binary.getOriginalClauseSequence().orElseThrow());
				assertEquals(rules, binary.deepCopy().getOriginalClauseSequence().orElseThrow());
				assertTrue(argument(binary, lp).getWitness(lp).isPresent());
				checked++;
			}
		}
		assertTrue(checked > 0);
	}

	/**
	 * Resolved prefixes may precede pending suffixes; skipped prefixes stay untracked.
	 * Generic replay also rejects an incomplete macro with multiple goals left.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsSuffixesButRejectsSkippedFactsAndIncompleteReplay() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(s(X)), ignored(X).");
		RuleLp fact = rule("ok(X).");
		Lp lp = program(List.of(source, fact), true);
		BinaryRuleLp projection = (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(source,
				List.of(OriginalFactLp.fromOriginal(fact, 1)), 2).iterator().next();
		assertEquals(List.of(source, fact), projection.getOriginalClauseSequence().orElseThrow());
		assertTrue(argument(projection, lp).getWitness(lp).isPresent());
		FactPrefixRuleLp working = FactPrefixRuleLp.fromOriginal(source, 0);
		assertTrue(working.project(2, 1).getOriginalClauseSequence().isEmpty());
		assertTrue(working.afterFact(OriginalFactLp.fromOriginal(fact, 1), 1, 1)
				.project(2, 2).getOriginalClauseSequence().isEmpty());
		assertNull(LpSldWitnessReplay.reconstruct(List.of(source, fact)));
		RuleLp derivedStep = rule("ok(X) :- auxiliary(X).");
		assertNull(LpSldWitnessReplay.reconstruct(List.of(source, derivedStep)));
	}

	/**
	 * Recorded identities alone cannot authorize a macro that omitted a fact's
	 * binding. Foreign facts with identical text are rejected by identity.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsForgedBindingsAndForeignFacts() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(s(X)).");
		RuleLp fact = rule("ok(a).");
		FactPrefixRuleLp working = FactPrefixRuleLp.fromOriginal(source, 0);
		BinaryRuleLp forged = working.afterFact(OriginalFactLp.fromOriginal(fact, 1), 0, 1).project(1, 2);
		Lp lp = program(List.of(source, fact), true);
		assertTrue(argument(forged, lp).getWitness(lp).isEmpty());
		RuleLp generic = rule("ok(X).");
		BinaryRuleLp valid = macro(source, List.of(generic));
		Lp foreign = program(List.of(source, rule("ok(X).")), true);
		assertThrows(IllegalArgumentException.class, () -> argument(valid, foreign).getWitness(foreign));
	}

	/**
	 * The replay bound applies to all pending goals together after a fact
	 * duplicates a shared term, even when each goal individually is small.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsPendingGoalsAndPreservesInterruption() throws IOException {
		String tree = "a";
		for (int i = 0; i < 10; i++) tree = "f(" + tree + "," + tree + ")";
		List<RuleLp> rules = List.of(rule("p(X) :- bind(Y), ok(Y), ok(Y), p(X)."),
				rule("bind(" + tree + ")."), rule("ok(X)."));
		BinaryRuleLp macro = macro(rules.getFirst(), rules.subList(1, 3));
		Lp lp = program(rules, true);
		assertTrue(argument(macro, lp).getWitness(lp).isEmpty());
		List<RuleLp> small = List.of(rule("p(X) :- ok(X), p(s(X))."), rule("ok(X)."));
		Lp smallLp = program(small, true);
		ArgumentModeLp valid = argument(macro(small.getFirst(), small.subList(1, 2)), smallLp);
		Thread.currentThread().interrupt();
		try { assertTrue(valid.getWitness(smallLp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(valid.getWitness(smallLp).isPresent());
	}

	/**
	 * Runs the binary proof search directly to avoid competing prover threads.
	 *
	 * @param lp the input program
	 * @return the resulting proof
	 */
	private static Proof prove(Lp lp) {
		return new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
	}

	/**
	 * Unfolds all original prefix facts, selecting the recursive identity lift.
	 *
	 * @param source the multi-body clause
	 * @param facts the available original facts
	 * @return the resulting recursive binary macro
	 */
	private static BinaryRuleLp macro(RuleLp source, List<RuleLp> facts) {
		List<UnfoldedRuleLp> lifted = facts.stream().map(f -> (UnfoldedRuleLp) OriginalFactLp.fromOriginal(f, 1)).toList();
		return RuleLpBinaryUnfolder.unfold(source, lifted, 2).stream()
				.filter(r -> r instanceof BinaryRuleLp binary && binary.getBodyPredicateSymbol() == source.getHead().getRootSymbol())
				.map(r -> (BinaryRuleLp) r).findFirst().orElseThrow();
	}

	/**
	 * Builds a unit looping pair with fresh DN positions.
	 *
	 * @param macro the binary macro
	 * @return its pair
	 */
	private static LoopingPair pair(BinaryRuleLp macro) {
		return new LoopingPair(List.of(macro), new SoP(List.of(macro)));
	}

	/**
	 * Builds the mode argument justified by the macro.
	 *
	 * @param macro the binary macro
	 * @param lp the input program and mode
	 * @return the argument
	 */
	private static ArgumentModeLp argument(BinaryRuleLp macro, Lp lp) {
		LoopingPair pair = pair(macro);
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
	}

	/**
	 * Executes an action sequence as leftmost SLD on a full list of goals.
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
			current = step(current, rules.get(action.ruleNumber() - 1));
		}
		return current;
	}

	/**
	 * Independently resolves one original clause using its explicit MGU on all
	 * remaining goals. A common copy map preserves residual variable sharing.
	 *
	 * @param goals the current goals
	 * @param source the original clause
	 * @return the resulting goals
	 */
	private static List<Function> step(List<Function> goals, RuleLp source) {
		Map<Term, Term> copies = new HashMap<>();
		Function head = (Function) source.getHead().deepCopy(copies);
		List<Function> body = new ArrayList<>();
		for (int i = 0; i < source.getBodyLength(); i++) body.add((Function) source.getBody(i).deepCopy(copies));
		Map<Term, Term> goalCopies = new HashMap<>();
		List<Function> current = goals.stream().map(g -> (Function) g.deepCopy(goalCopies)).toList();
		Substitution mgu = new Substitution();
		assertTrue(head.unifyWith(current.getFirst(), mgu));
		body.addAll(current.subList(1, current.size()));
		Map<Term, Term> resultCopies = new HashMap<>();
		return body.stream().map(g -> (Function) g.apply(mgu).deepCopy(resultCopies)).toList();
	}

	/**
	 * Builds a p/1 input program with the requested mode.
	 *
	 * @param rules the input clauses
	 * @param ground whether the argument must be ground
	 * @return the program
	 */
	private static Lp program(List<RuleLp> rules, boolean ground) {
		return new Lp("fact-prefix", rules, new Mode(FunctionSymbol.intern("p", 1), ground ? List.of(0) : List.of()));
	}

	/**
	 * Parses a clause in its own variable scope.
	 *
	 * @param text the clause text
	 * @return the clause
	 * @throws IOException if parsing fails
	 */
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}

	/**
	 * Parses an atom in its own variable scope.
	 *
	 * @param text the atom text
	 * @return the atom
	 * @throws IOException if parsing fails
	 */
	private static Function atom(String text) throws IOException {
		return (Function) new ParserString().parseTerm(text, new HashMap<>());
	}
}
