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

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.Lp;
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
import fr.univreunion.nti.term.Variable;

/**
 * Validates composed LP witnesses against original clauses, including generic
 * reconstruction, nonground SLD resolution and unsupported ancestry.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class ComposedUnitLoopLpWitnessTest {
	/**
	 * The real binary prover exports mutual recursion in original input order.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsMutualRecursionAndReplaysSeveralPasses() throws IOException {
		List<RuleLp> rules = List.of(rule("unused(a)."), rule("p(X) :- q(X)."), rule("q(X) :- p(s(X))."));
		Lp lp = program(rules, true);
		Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(3, "1"))), witness.loop());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		assertEquals(DerivationWitness.Strategy.LEFTMOST, witness.strategy());
		Function current = atom(witness.start());
		for (int n = 1; n <= 8; n++) {
			current = pass(current, rules, witness);
			assertEquals("p(" + "s(".repeat(n) + "a" + ")".repeat(n) + ")", current.toString());
		}
		assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		assertEquals(before, proof.toString());
		assertEquals("p(_0) :- q(_0).", rules.get(1).toString());
		assertEquals("q(_0) :- p(s(_0)).", rules.get(2).toString());
	}

	/**
	 * Later unifications specialize the original head, including across nested
	 * compositions. Copies, identity lifts and input reordering keep provenance.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void retainsThreeClauseHistoryAndSpecializesTheHead() throws IOException, InterruptedException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(X)."), rule("q(s(Y)) :- r(Y)."), rule("r(Z) :- p(s(Z))."));
		Lp lp = program(rules, true);
		LpBinaryUnfolder unfolder = new LpBinaryUnfolder(lp);
		unfolder.unfoldNext(1);
		unfolder.unfoldNext(2);
		BinaryRuleLp macro = unfolder.unfoldNext(3).stream().map(r -> (BinaryRuleLp) r)
				.filter(r -> r.getHeadPredicateSymbol() == lp.getMode().getPredSymbol()).findFirst().orElseThrow();
		assertEquals("p(s(_0)) :- p(s(_0))", macro.toString());
		for (BinaryRuleLp copy : List.of(macro, macro.deepCopy(), macro.deepCopy(9),
				(BinaryRuleLp) IdentityBinaryUnfolder.unfold(macro, 0, 4),
				(BinaryRuleLp) RuleLpBinaryUnfolder.unfold(macro, List.of(), 1).iterator().next())) {
			assertTrue(copy.getDirectOriginalRule().isEmpty());
			assertEquals(rules, copy.getOriginalClauseSequence().orElseThrow());
			assertThrows(UnsupportedOperationException.class, () -> copy.getOriginalClauseSequence().orElseThrow().clear());
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals("p(s(a))", witness.start());
			List<RuleLp> reordered = List.of(rules.get(2), rules.get(0), rules.get(1));
			DerivationWitness renumbered = argument(copy, lp).getWitness(program(reordered, true)).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(3, "1"),
					new WitnessAction(1, "1"))), renumbered.loop());
			assertEquals("p(s(a))", pass(atom(renumbered.start()), reordered, renumbered).toString());
		}
	}

	/**
	 * A nonground list tail keeps resolving; grounding it would lose the loop.
	 * Body-only variables are standardized apart for every original step.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsListsAndBodyOnlyVariables() throws IOException {
		for (List<RuleLp> rules : List.of(
				List.of(rule("p([X|Xs]) :- q(Xs)."), rule("q(Y) :- p(Y).")),
				List.of(rule("p(X) :- q(Y)."), rule("q(Z) :- p(s(Z)).")))) {
			Lp lp = program(rules, false);
			BinaryRuleLp macro = compose(direct(rules.get(0)), direct(rules.get(1)));
			ArgumentModeLp argument = argument(macro, lp);
			DerivationWitness witness = argument.getWitness(lp).orElseThrow();
			Function current = atom(witness.start());
			for (int n = 0; n < 8; n++) current = pass(current, rules, witness);
			assertFalse(current.isGround());
			if (witness.start().startsWith("p(["))
				assertTrue(new ArgumentModeLp(lp.getMode(), atom("p([a])"), pair(macro)).getWitness(lp).isEmpty());
		}
	}

	/**
	 * Repeated occurrences of one original clause use fresh variants.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void repeatsTheSameOriginalClause() throws IOException {
		RuleLp source = rule("p(X) :- p(s(X)).");
		BinaryRuleLp macro = compose(direct(source), direct(source));
		Lp lp = program(List.of(source), true);
		DerivationWitness witness = argument(macro, lp).getWitness(lp).orElseThrow();
		assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(1, "1"))), witness.loop());
		assertEquals("p(s(s(a)))", pass(atom(witness.start()), List.of(source), witness).toString());
	}

	/**
	 * Unknown ancestry remains unavailable after composition, copying and lifting.
	 * A foreign clause with identical text cannot replace an input identity.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsUnavailableAndForeignAncestry() throws IOException {
		RuleLp source = rule("p(X) :- p(X).");
		Lp lp = program(List.of(source), true);
		BinaryRuleLp tracked = direct(source);
		BinaryRuleLp unknown = new BinaryRuleLp(tracked.getHead(), tracked.getBody(0), 0);
		for (BinaryRuleLp macro : List.of(compose(tracked, unknown), compose(unknown, tracked))) {
			assertTrue(macro.getOriginalClauseSequence().isEmpty());
			assertTrue(macro.deepCopy().getOriginalClauseSequence().isEmpty());
			assertTrue(((BinaryRuleLp) IdentityBinaryUnfolder.unfold(macro, 0, 1)).getOriginalClauseSequence().isEmpty());
			assertTrue(argument(macro, lp).getWitness(lp).isEmpty());
		}
		BinaryRuleLp macro = compose(tracked, direct(rule("p(X) :- p(X).")));
		assertThrows(IllegalArgumentException.class, () -> argument(macro, lp).getWitness(lp));
	}

	/**
	 * Generic replay rejects incompatible and cyclic unifications even when
	 * fabricated macro endpoints satisfy the unit-loop criterion.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsFabricatedCompositions() throws IOException {
		for (List<RuleLp> rules : List.of(
				List.of(rule("p(X) :- q(a)."), rule("r(Y) :- p(Y).")),
				List.of(rule("p(X) :- q(X,X)."), rule("q(Y,s(Y)) :- p(a).")))) {
			BinaryRuleLp forged = BinaryRuleLp.fromMatchedComposition(direct(rules.get(0)), direct(rules.get(1)), 2);
			Lp lp = program(rules, true);
			assertTrue(argument(forged, lp).getWitness(lp).isEmpty());
		}
	}

	/**
	 * A shared renaming across both endpoints is required, and an instance of
	 * the correct macro is insufficient even if a sampled pass succeeds.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsAlteredSharingAndSpecializedMacros() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,Y) :- q(X,Y)."), rule("q(X,Y) :- p(X,Y)."));
		Lp lp = new Lp("sharing", rules, new Mode(FunctionSymbol.intern("p", 2), List.of()));
		BinaryRuleLp macro = compose(direct(rules.get(0)), direct(rules.get(1)));
		BinaryRuleLp altered = macro.deepCopy();
		Substitution swap = new Substitution();
		swap.addReplace((Variable) altered.getHead().get(0), altered.getHead().get(1));
		swap.addReplace((Variable) altered.getHead().get(1), altered.getHead().get(0));
		altered.getBody(0).applyInPlace(swap);
		assertTrue(macro.getHead().isVariantOf(altered.getHead()));
		assertTrue(macro.getBody(0).isVariantOf(altered.getBody(0)));
		assertTrue(argument(altered, lp).getWitness(lp).isEmpty());
		BinaryRuleLp specialized = macro.deepCopy();
		assertTrue(specialized.getHead().unifyWith(atom("p(a,a)")));
		assertTrue(argument(specialized, lp).getWitness(lp).isEmpty());
		assertTrue(argument(macro, lp).getWitness(lp).isPresent());
	}

	/**
	 * Traces stay bounded, including shared subtrees and very skewed histories.
	 * Interruption does not clear the caller's flag or damage retained metadata.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsHistoryAndPreservesInterruption() throws IOException {
		RuleLp source = rule("p(X) :- p(X).");
		Lp lp = program(List.of(source), true);
		BinaryRuleLp leaf = direct(source), balanced = leaf, skewed = leaf;
		for (int i = 0; i < 12; i++) balanced = compose(balanced, balanced);
		for (int i = 1; i < 4096; i++) skewed = compose(skewed, leaf);
		for (BinaryRuleLp macro : List.of(balanced, skewed)) {
			assertEquals(4096, argument(macro, lp).getWitness(lp).orElseThrow().loop().getFirst().size());
			BinaryRuleLp excessive = compose(macro, leaf);
			assertTrue(excessive.getOriginalClauseSequence().isEmpty());
			assertTrue(argument(excessive.deepCopy(), lp).getWitness(lp).isEmpty());
		}
		ArgumentModeLp valid = argument(balanced, lp);
		Thread.currentThread().interrupt();
		try {
			assertTrue(balanced.getOriginalClauseSequence().isEmpty());
			assertTrue(valid.getWitness(lp).isEmpty());
		} finally { assertTrue(Thread.interrupted()); }
		assertTrue(valid.getWitness(lp).isPresent());
	}

	/**
	 * Large intermediate terms are rejected even when final macro endpoints
	 * are small. Bounds must follow variables bound by unification.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsOversizedIntermediateTerms() throws IOException {
		String deep = "s(".repeat(40) + "X" + ")".repeat(40);
		List<RuleLp> rules = List.of(rule("p(X) :- q(" + deep + ")."),
				rule("q(X) :- r(" + deep + ")."), rule("r(X) :- p(a)."));
		BinaryRuleLp macro = compose(compose(direct(rules.get(0)), direct(rules.get(1))), direct(rules.get(2)));
		assertEquals("p(_0) :- p(a)", macro.toString());
		Lp lp = program(rules, true);
		assertTrue(argument(macro, lp).getWitness(lp).isEmpty());
	}

	/**
	 * Resolves every action with a fresh original clause, independently of export.
	 *
	 * @param query the current singleton goal
	 * @param rules the input clauses
	 * @param witness the exported witness
	 * @return the singleton after one loop pass
	 */
	private static Function pass(Function query, List<RuleLp> rules, DerivationWitness witness) {
		Function current = query;
		for (WitnessAction action : witness.loop().getFirst()) {
			assertEquals("1", action.position());
			BinaryRuleLp fresh = direct(rules.get(action.ruleNumber() - 1));
			Substitution mgu = new Substitution();
			assertTrue(fresh.getHead().unifyWith(current.deepCopy(), mgu));
			current = (Function) fresh.getBody(0).apply(mgu);
		}
		return current;
	}

	/**
	 * Composes through the real semantic unfolding path with variable-disjoint copies.
	 *
	 * @param first the source macro
	 * @param second the continuation macro
	 * @return the composed binary rule
	 */
	private static BinaryRuleLp compose(BinaryRuleLp first, BinaryRuleLp second) {
		return (BinaryRuleLp) BinaryUnfoldingRuleApplicator.unfoldAtIndex(0, second, first,
				new ArrayList<>(), 0, Math.max(first.getIteration(), second.getIteration()) + 1)
				.iterator().next();
	}

	/**
	 * Lifts one original clause with its identity.
	 *
	 * @param rule the original clause
	 * @return its tracked binary lift
	 */
	private static BinaryRuleLp direct(RuleLp rule) {
		return BinaryRuleLp.fromOriginal(rule, 0);
	}

	/**
	 * Computes the DN positions for a unit pair.
	 *
	 * @param rule the macro
	 * @return its unit pair
	 */
	private static LoopingPair pair(BinaryRuleLp rule) {
		return new LoopingPair(List.of(rule), new SoP(List.of(rule)));
	}

	/**
	 * Builds the argument justified for the declared mode.
	 *
	 * @param rule the macro
	 * @param lp the program
	 * @return the mode argument
	 */
	private static ArgumentModeLp argument(BinaryRuleLp rule, Lp lp) {
		LoopingPair pair = pair(rule);
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
	}

	/**
	 * Builds an input with the specified mode for p/1.
	 *
	 * @param rules the input clauses
	 * @param ground whether p/1 has input mode
	 * @return the program
	 */
	private static Lp program(List<RuleLp> rules, boolean ground) {
		return new Lp("composed", rules, new Mode(FunctionSymbol.intern("p", 1), ground ? List.of(0) : List.of()));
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
