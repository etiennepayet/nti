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
 * Checks stems leading into terminal unit loops, including composed macros,
 * incremental DN validation and nonground continuation under leftmost SLD.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class ExtendedLoopingPairLpWitnessTest {
	/**
	 * The real binary prover finds an extended pair at the first iteration.
	 * Its first rule runs once, and only the last rule repeats.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsAStemFromTheRealProver() throws IOException {
		List<RuleLp> rules = List.of(rule("unused(a)."), rule("p(X) :- q(X)."), rule("q(X) :- q(s(X))."));
		Lp lp = program(rules, "p", true);
		Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertEquals(List.of(new WitnessAction(2, "1")), witness.stem());
		assertEquals(List.of(List.of(new WitnessAction(3, "1"))), witness.loop());
		assertEquals(DerivationWitness.Strategy.LEFTMOST, witness.strategy());
		assertEquals("root", witness.loopPrefix());
		Function current = execute(atom(witness.start()), rules, witness.stem());
		assertEquals("q(a)", current.toString());
		for (int n = 1; n <= 8; n++) {
			current = execute(current, rules, witness.loop().getFirst());
			assertEquals("q(" + "s(".repeat(n) + "a" + ")".repeat(n) + ")", current.toString());
		}
		assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		assertEquals(before, proof.toString());
		assertEquals("p(_0) :- q(_0).", rules.get(1).toString());
		assertEquals("q(_0) :- q(s(_0)).", rules.get(2).toString());
	}

	/**
	 * Multiple stem macros and a composed terminal loop retain execution order
	 * through copies and input renumbering. Every original clause stays unchanged.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsComposedStemAndLoopAndRenumbersOriginalClauses() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- a(X)."), rule("a(X) :- b(X)."),
				rule("b(X) :- q(X)."), rule("q(X) :- r(X)."), rule("r(X) :- q(s(X))."));
		List<String> before = rules.stream().map(RuleLp::toString).toList();
		List<BinaryRuleLp> macros = List.of(compose(direct(rules.get(0)), direct(rules.get(1))),
				direct(rules.get(2)), compose(direct(rules.get(3)), direct(rules.get(4))));
		Lp lp = program(rules, "p", true);
		for (List<BinaryRuleLp> sequence : List.of(macros, macros.stream().map(BinaryRuleLp::deepCopy).toList())) {
			ArgumentModeLp argument = argument(sequence, lp);
			DerivationWitness witness = argument.getWitness(lp).orElseThrow();
			assertEquals(actions(1, 2, 3), witness.stem());
			assertEquals(List.of(actions(4, 5)), witness.loop());
			Function current = execute(atom(witness.start()), rules, witness.stem());
			assertEquals("q(a)", current.toString());
			for (int n = 0; n < 5; n++) current = execute(current, rules, witness.loop().getFirst());
			assertEquals("q(s(s(s(s(s(a))))))", current.toString());
			List<RuleLp> reordered = List.of(rules.get(4), rules.get(3), rules.get(2), rules.get(1), rules.get(0));
			DerivationWitness renumbered = argument.getWitness(program(reordered, "p", true)).orElseThrow();
			assertEquals(actions(5, 4, 3), renumbered.stem());
			assertEquals(List.of(actions(2, 1)), renumbered.loop());
			assertEquals("q(s(a))", execute(execute(atom(renumbered.start()), reordered,
					renumbered.stem()), reordered, renumbered.loop().getFirst()).toString());
		}
		assertEquals(before, rules.stream().map(RuleLp::toString).toList());
	}

	/**
	 * DN restrictions propagate from the suffix to the entry mode. A nonground
	 * tail can be instantiated indefinitely; a finite ground list cannot.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesNongroundQueriesAndRejectsGroundInstances() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(X)."), rule("q([X|Xs]) :- q(Xs)."));
		List<BinaryRuleLp> macros = rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList();
		Lp lp = program(rules, "p", false);
		LoopingPair pair = checkedPair(macros);
		DerivationWitness witness = argument(macros, lp).getWitness(lp).orElseThrow();
		assertEquals("p(_0)", witness.start());
		Function current = execute(atom(witness.start()), rules, witness.stem());
		for (int n = 0; n < 8; n++) current = execute(current, rules, witness.loop().getFirst());
		assertEquals("q(_0)", current.toString());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p([a])"), pair).getWitness(lp).isEmpty());
		Lp ground = program(rules, "p", true);
		assertNull(pair.provesNonTerminationOf(ground.getMode()));
		assertTrue(new ArgumentModeLp(ground.getMode(), atom("p([a])"), pair).getWitness(ground).isEmpty());
	}

	/**
	 * Variables introduced only in a stem body stay fresh and may feed a
	 * nonground terminal loop even when the entry mode requires a ground input.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsFreshBodyVariablesInTheStem() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(Y)."), rule("q([H|T]) :- q(T)."));
		Lp lp = program(rules, "p", true);
		DerivationWitness witness = argument(rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList(), lp)
				.getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		Function current = execute(atom(witness.start()), rules, witness.stem());
		assertFalse(current.isGround());
		for (int n = 0; n < 5; n++) current = execute(current, rules, witness.loop().getFirst());
		assertEquals("q(_0)", current.toString());
	}

	/**
	 * One successful loop pass cannot replace the DN extension check: this
	 * prefix reaches q(s(a)), then q(a), which cannot take a second loop step.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsAnInvalidExtensionDespiteSuccessfulFiniteReplay() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(s(a))."), rule("q(s(X)) :- q(X)."));
		Lp lp = program(rules, "p", true);
		List<BinaryRuleLp> macros = rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList();
		LoopingPair terminal = checkedPair(List.of(macros.getLast()));
		assertSame(terminal, terminal.add(macros.getFirst()));
		assertEquals("q(a)", execute(atom("p(a)"), rules, actions(1, 2)).toString());
		assertTrue(forged(macros, lp, "p(a)").getWitness(lp).isEmpty());
	}

	/**
	 * Rechecks every link and the terminal unit criterion, ignoring forged tau.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsBrokenChainsAndInvalidTerminalLoops() throws IOException {
		for (List<RuleLp> rules : List.of(
				List.of(rule("p(X) :- wrong(X)."), rule("q(X) :- q(s(X)).")),
				List.of(rule("p(X) :- q(X)."), rule("q(X) :- wrong(X)."), rule("r(X) :- r(X).")),
				List.of(rule("p(X) :- q(X)."), rule("q(a) :- q(b).")))) {
			Lp lp = program(rules, "p", false);
			List<BinaryRuleLp> macros = rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList();
			assertTrue(forged(macros, lp, "p(X)").getWitness(lp).isEmpty());
		}
		Lp empty = program(List.of(), "p", false);
		assertTrue(forged(List.of(), empty, "p(X)").getWitness(empty).isEmpty());
	}

	/**
	 * Unknown ancestry in either part cannot be exported. Clause
	 * identities in the stem and loop are checked against the supplied program.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsUnsupportedAncestryAndForeignIdentities() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(X)."), rule("q(X) :- q(X)."));
		Lp lp = program(rules, "p", true);
		for (int missing = 0; missing < 2; missing++) {
			List<BinaryRuleLp> macros = new ArrayList<>(rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList());
			BinaryRuleLp tracked = macros.get(missing);
			macros.set(missing, new BinaryRuleLp(tracked.getHead(), tracked.getBody(0), 0));
			assertTrue(argument(macros, lp).getWitness(lp).isEmpty());
			macros.set(missing, direct(rule(rules.get(missing).toString())));
			ArgumentModeLp foreign = argument(macros, lp);
			assertThrows(IllegalArgumentException.class, () -> foreign.getWitness(lp));
		}
	}

	/**
	 * Independent endpoint variants cannot conceal altered variable sharing in
	 * a prefix macro, even when the resulting rule admits a valid DN extension.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsAlteredPrefixMacroSharing() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X,Y) :- a(X,Y)."), rule("a(X,Y) :- q(X,Y)."), rule("q(X,Y) :- q(X,Y)."));
		BinaryRuleLp macro = compose(direct(rules.get(0)), direct(rules.get(1)));
		BinaryRuleLp altered = macro.deepCopy();
		Substitution swap = new Substitution();
		swap.addReplace((Variable) altered.getHead().get(0), altered.getHead().get(1));
		swap.addReplace((Variable) altered.getHead().get(1), altered.getHead().get(0));
		altered.getBody(0).applyInPlace(swap);
		assertTrue(macro.getHead().isVariantOf(altered.getHead()));
		assertTrue(macro.getBody(0).isVariantOf(altered.getBody(0)));
		Lp lp = new Lp("sharing", rules, new Mode(FunctionSymbol.intern("p", 2), List.of()));
		assertTrue(argument(List.of(altered, direct(rules.getLast())), lp).getWitness(lp).isEmpty());
		assertTrue(argument(List.of(macro, direct(rules.getLast())), lp).getWitness(lp).isPresent());
	}

	/**
	 * The action budget covers the stem plus one loop pass, not each macro
	 * separately. The chain length is bounded before quadratic DN reconstruction.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsTheWholeTraceAndChainLength() throws IOException {
		RuleLp source = rule("p(X) :- p(X).");
		Lp lp = program(List.of(source), "p", true);
		BinaryRuleLp leaf = direct(source);
		BinaryRuleLp macro = leaf;
		for (int i = 0; i < 11; i++) macro = compose(macro, macro);
		DerivationWitness limit = argument(List.of(macro, macro), lp).getWitness(lp).orElseThrow();
		assertEquals(2048, limit.stem().size());
		assertEquals(2048, limit.loop().getFirst().size());
		assertTrue(argument(List.of(leaf, macro, macro), lp).getWitness(lp).isEmpty());
		assertEquals(127, argument(Collections.nCopies(128, leaf), lp).getWitness(lp).orElseThrow().stem().size());
		assertTrue(forged(Collections.nCopies(129, leaf), lp, "p(a)").getWitness(lp).isEmpty());
	}

	/**
	 * Separate macros can collectively create oversized intermediate goals.
	 * Both depth and expanded node count must be checked during stem replay.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsIntermediateGoalsAcrossMacros() throws IOException {
		String deep = "s(".repeat(40) + "X" + ")".repeat(40);
		List<RuleLp> deepRules = List.of(rule("p(X) :- q(" + deep + ")."),
				rule("q(X) :- r(" + deep + ")."), rule("r(X) :- r(X)."));
		List<RuleLp> wideRules = new ArrayList<>();
		for (int i = 0; i < 12; i++) wideRules.add(rule("p" + i + "(X) :- p" + (i + 1) + "(f(X,X))."));
		wideRules.add(rule("p12(X) :- p12(X)."));
		for (List<RuleLp> rules : List.of(deepRules, wideRules)) {
			Lp lp = program(rules, rules.getFirst().getHead().getRootSymbol().toString(), true);
			assertTrue(argument(rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList(), lp)
					.getWitness(lp).isEmpty());
		}
	}

	/**
	 * Export preserves interruption and leaves a reusable pair unchanged.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesInterruptionAndRejectsMismatchedModes() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- q(X)."), rule("q(X) :- q(s(X))."));
		Lp lp = program(rules, "p", true);
		List<BinaryRuleLp> macros = rules.stream().map(ExtendedLoopingPairLpWitnessTest::direct).toList();
		ArgumentModeLp valid = argument(macros, lp);
		Thread.currentThread().interrupt();
		try { assertTrue(valid.getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(valid.getWitness(lp).isPresent());
		LoopingPair pair = checkedPair(macros);
		assertTrue(new ArgumentModeLp(program(rules, "p", false).getMode(), atom("p(a)"), pair).getWitness(lp).isEmpty());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p(X)"), pair).getWitness(lp).isEmpty());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("q(a)"), pair).getWitness(lp).isEmpty());
	}

	/**
	 * Replays original clauses independently of the exporter, one SLD step per action.
	 *
	 * @param query the singleton query
	 * @param rules the input clauses
	 * @param actions the ordered actions to execute
	 * @return the resulting singleton query
	 */
	private static Function execute(Function query, List<RuleLp> rules, List<WitnessAction> actions) {
		Function current = query;
		for (WitnessAction action : actions) {
			assertEquals("1", action.position());
			BinaryRuleLp fresh = direct(rules.get(action.ruleNumber() - 1));
			Substitution mgu = new Substitution();
			assertTrue(fresh.getHead().unifyWith(current.deepCopy(), mgu));
			current = (Function) fresh.getBody(0).apply(mgu);
		}
		return current;
	}

	/**
	 * Creates expected actions from one-based clause numbers.
	 *
	 * @param numbers the clause numbers
	 * @return the leftmost actions
	 */
	private static List<WitnessAction> actions(int... numbers) {
		List<WitnessAction> result = new ArrayList<>();
		for (int number : numbers) result.add(new WitnessAction(number, "1"));
		return result;
	}

	/**
	 * Constructs a valid pair by the same incremental criteria as proof search.
	 *
	 * @param rules the macros in execution order
	 * @return the extended pair
	 */
	private static LoopingPair checkedPair(List<BinaryRuleLp> rules) {
		BinaryRuleLp terminal = rules.getLast();
		SoP tau = new SoP(List.of(terminal));
		assertTrue(terminal.isTauUnitLoop(tau));
		LoopingPair pair = new LoopingPair(List.of(terminal), tau);
		for (int i = rules.size() - 2; i >= 0; i--) {
			LoopingPair extended = pair.add(rules.get(i));
			assertNotSame(pair, extended);
			pair = extended;
		}
		return pair;
	}

	/**
	 * Computes a justified starting query for a valid pair.
	 *
	 * @param macros the macros
	 * @param lp the input program and mode
	 * @return the resulting argument
	 */
	private static ArgumentModeLp argument(List<BinaryRuleLp> macros, Lp lp) {
		LoopingPair pair = checkedPair(macros);
		Function query = pair.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pair);
	}

	/**
	 * Supplies an unchecked pair and a claimed query to test independent validation.
	 *
	 * @param macros the claimed sequence
	 * @param lp the program and declared mode
	 * @param query the claimed starting query
	 * @return the unchecked argument
	 * @throws IOException if parsing fails
	 */
	private static ArgumentModeLp forged(List<BinaryRuleLp> macros, Lp lp, String query) throws IOException {
		return new ArgumentModeLp(lp.getMode(), atom(query), new LoopingPair(macros, new SoP(List.of())));
	}

	/**
	 * Composes macros through the production unfolding path.
	 *
	 * @param first the source macro
	 * @param second its continuation
	 * @return the composed macro
	 */
	private static BinaryRuleLp compose(BinaryRuleLp first, BinaryRuleLp second) {
		return (BinaryRuleLp) BinaryUnfoldingRuleApplicator.unfoldAtIndex(0, second, first,
				new ArrayList<>(), 0, Math.max(first.getIteration(), second.getIteration()) + 1).iterator().next();
	}

	/**
	 * Lifts a single original clause with its identity.
	 *
	 * @param source the input clause
	 * @return the tracked binary rule
	 */
	private static BinaryRuleLp direct(RuleLp source) {
		return BinaryRuleLp.fromOriginal(source, 0);
	}

	/**
	 * Builds an input with a mode on a unary predicate.
	 *
	 * @param rules the clauses in input order
	 * @param predicate the query predicate name
	 * @param ground whether its argument must be ground
	 * @return the program
	 */
	private static Lp program(List<RuleLp> rules, String predicate, boolean ground) {
		return new Lp("extended", rules, new Mode(FunctionSymbol.intern(predicate, 1), ground ? List.of(0) : List.of()));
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
