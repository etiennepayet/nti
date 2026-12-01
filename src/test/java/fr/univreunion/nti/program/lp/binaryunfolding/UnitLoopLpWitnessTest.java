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
import fr.univreunion.nti.program.lp.UnfoldedRuleLp;
import fr.univreunion.nti.program.lp.argument.ArgumentModeLp;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.PrologTuple;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Checks original-clause provenance, DN proofs, modes and actual SLD steps.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class UnitLoopLpWitnessTest {
	/**
	 * Exercises the actual binary prover and repeats the exported original clause.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsRecognizedGroundGrowthAndReplaysSld() throws IOException {
		RuleLp rule = rule("p(X) :- p(s(X)).");
		Lp lp = program(List.of(rule("unused(a)."), rule), true);
		Proof proof = new LpBinaryNonTerminationProver(lp).prove(new AnalysisContext(false, null),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		String before = proof.toString();
		DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
		assertEquals("p(a)", witness.start());
		assertEquals(DerivationWitness.Strategy.LEFTMOST, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		assertEquals(List.of(List.of(new WitnessAction(2, "1"))), witness.loop());
		Function current = atom(witness.start());
		for (int i = 1; i <= 8; i++) {
			current = step(current, rule);
			assertEquals("p(" + "s(".repeat(i) + "a" + ")".repeat(i) + ")", current.toString());
		}
		assertEquals(before, proof.toString());
		assertEquals("p(_0) :- p(s(_0)).", rule.toString());
	}

	/**
	 * Nonground recursive descent keeps resolving by instantiating the query.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsNongroundDescentWithoutGroundingAwayTheLoop() throws IOException {
		RuleLp rule = rule("p(s(X)) :- p(X).");
		Lp lp = program(List.of(rule), false);
		BinaryRuleLp binary = direct(rule);
		ArgumentModeLp argument = argument(binary, lp.getMode());
		DerivationWitness witness = argument.getWitness(lp).orElseThrow();
		Function current = atom(witness.start());
		assertEquals("p(s(_0))", current.toString());
		for (int i = 0; i < 8; i++) current = step(current, rule);
		assertEquals("p(_0)", current.toString());
		LoopingPair pair = pair(binary);
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p(s(a))"), pair).getWitness(lp).isEmpty());
		Lp groundMode = program(List.of(rule), true);
		assertNull(pair.provesNonTerminationOf(groundMode.getMode()));
		assertTrue(new ArgumentModeLp(groundMode.getMode(), atom("p(s(a))"), pair).getWitness(groundMode).isEmpty());
	}

	/**
	 * Checks list terms, fresh clause variables and non-ground starting queries.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsRecursiveListDescent() throws IOException {
		RuleLp rule = rule("p([X|Xs]) :- p(Xs).");
		Lp lp = program(List.of(rule), false);
		DerivationWitness witness = argument(direct(rule), lp.getMode()).getWitness(lp).orElseThrow();
		Function current = atom(witness.start());
		assertEquals("p([_0|_1])", current.toString());
		for (int i = 0; i < 5; i++) current = step(current, rule);
		assertEquals("p(_0)", current.toString());
	}

	/**
	 * Empty lists and body-only variables are valid LP terms, unlike tuples
	 * which this first exporter deliberately excludes.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsEmptyListsAndFreshBodyVariablesButDeclinesTuples() throws IOException {
		for (String text : List.of("p([]) :- p([]).", "p(X) :- p(Y).")) {
			RuleLp rule = rule(text);
			Lp lp = program(List.of(rule), true);
			DerivationWitness witness = argument(direct(rule), lp.getMode()).getWitness(lp).orElseThrow();
			Function current = atom(witness.start());
			for (int i = 0; i < 4; i++) current = step(current, rule);
			assertEquals(witness.start().equals("p([])") ? "p([])" : "p(_0)", current.toString());
		}
		Function head = new Function(FunctionSymbol.intern("p", 1),
				List.of(new PrologTuple(List.of(new Variable(), new Variable()))));
		RuleLp tuple = new RuleLp(head, new Function[] { head });
		Lp lp = program(List.of(tuple), false);
		assertTrue(LoopingPairLpWitness.extract(List.of(direct(tuple)), lp, lp.getMode(), head).isEmpty());
	}

	/**
	 * Both copy APIs and identity lifting retain the exact original object.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void retainsOriginAcrossCopiesAndIdentityLifting() throws IOException {
		RuleLp rule = rule("p(X) :- p(X).");
		BinaryRuleLp binary = direct(rule);
		Lp lp = program(List.of(rule), true);
		for (BinaryRuleLp copy : List.of(binary, binary.deepCopy(), binary.deepCopy(9),
				(BinaryRuleLp) IdentityBinaryUnfolder.unfold(binary, 0, 3))) {
			assertSame(rule, copy.getDirectOriginalRule().orElseThrow());
			assertSame(copy.getHead().get(0), copy.getBody(0).get(0));
			assertNotSame(rule.getHead().get(0), copy.getHead().get(0));
			assertTrue(argument(copy, lp.getMode()).getWitness(lp).isPresent());
		}
	}

	/**
	 * Semantic unfolding must not masquerade as a single original clause.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void dropsDirectOriginOnSemanticUnfolding() throws IOException, InterruptedException {
		LpBinaryUnfolder unfolder = new LpBinaryUnfolder(List.of(
				rule("p(X) :- q(X)."), rule("q(X) :- p(X).")));
		assertTrue(unfolder.unfoldNext(1).stream().allMatch(r ->
				((BinaryRuleLp) r).getDirectOriginalRule().isPresent()));
		List<UnfoldedRuleLp> derived = unfolder.unfoldNext(2);
		assertFalse(derived.isEmpty());
		assertTrue(derived.stream().allMatch(r -> ((BinaryRuleLp) r).getDirectOriginalRule().isEmpty()));
		for (UnfoldedRuleLp rule : derived)
			assertTrue(((BinaryRuleLp) rule.deepCopy()).getDirectOriginalRule().isEmpty());
	}

	/**
	 * Original-fact prefixes and direct first-atom projections retain provenance.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void supportsFactPrefixesAndFirstAtomProjections() throws IOException, InterruptedException {
		RuleLp suffix = rule("p(X) :- p(X), q(X).");
		Lp suffixProgram = program(List.of(suffix), true);
		BinaryRuleLp projection = (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(suffix, List.of(), 1).iterator().next();
		assertTrue(projection.getDirectOriginalRule().isEmpty());
		assertEquals(List.of(suffix), projection.getOriginalClauseSequence().orElseThrow());
		assertTrue(argument(projection, suffixProgram.getMode()).getWitness(suffixProgram).isPresent());
		RuleLp prefix = rule("p(X) :- q(X), p(X).");
		RuleLp fact = rule("q(a).");
		Lp lp = program(List.of(prefix, fact), true);
		LpBinaryUnfolder unfolder = new LpBinaryUnfolder(lp);
		unfolder.unfoldNext(1);
		int supported = 0;
		for (UnfoldedRuleLp result : unfolder.unfoldNext(2))
			if (result instanceof BinaryRuleLp binary &&
					binary.getBodyPredicateSymbol() == prefix.getHead().getRootSymbol()) {
				assertTrue(binary.getDirectOriginalRule().isEmpty());
				assertEquals(List.of(prefix, fact), binary.getOriginalClauseSequence().orElseThrow());
				assertTrue(argument(binary, lp.getMode()).getWitness(lp).isPresent());
				supported++;
			}
		assertTrue(supported > 0);
		assertThrows(IllegalArgumentException.class, () -> BinaryRuleLp.fromOriginal(prefix, 0));
		assertThrows(IllegalArgumentException.class, () -> BinaryRuleLp.fromOriginal(fact, 0));
	}

	/**
	 * Rechecks the clause jointly; copied text or independent side variants are insufficient.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsUnknownForeignAndAlteredOrigins() throws IOException {
		RuleLp rule = rule("p(X,Y) :- p(X,Y).");
		Mode mode = new Mode(rule.getHead().getRootSymbol(), List.of());
		Lp lp = new Lp("sharing", List.of(rule), mode);
		BinaryRuleLp original = direct(rule);
		BinaryRuleLp unknown = new BinaryRuleLp(original.getHead(), original.getBody(0), 0);
		assertTrue(argument(unknown, mode).getWitness(lp).isEmpty());
		Lp foreign = new Lp("foreign", List.of(rule("p(X,Y) :- p(X,Y).")), mode);
		ArgumentModeLp valid = argument(original, mode);
		assertThrows(IllegalArgumentException.class, () -> valid.getWitness(foreign));
		BinaryRuleLp altered = original.deepCopy();
		Substitution swap = new Substitution();
		swap.addReplace((Variable) altered.getHead().get(0), altered.getHead().get(1));
		swap.addReplace((Variable) altered.getHead().get(1), altered.getHead().get(0));
		altered.getBody(0).applyInPlace(swap);
		assertTrue(original.getHead().isVariantOf(altered.getHead()));
		assertTrue(original.getBody(0).isVariantOf(altered.getBody(0)));
		LoopingPair forged = pair(altered);
		assertTrue(new ArgumentModeLp(mode, atom("p(X,Y)"), forged).getWitness(lp).isEmpty());
	}

	/**
	 * A forged DN set, wrong mode or wrong query cannot authorize export.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void reconstructsTheProofAndChecksTheMode() throws IOException {
		RuleLp rule = rule("p(a) :- p(b).");
		Lp lp = program(List.of(rule), true);
		LoopingPair forged = new LoopingPair(List.of(direct(rule)), new SoP(List.of()));
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p(a)"), forged).getWitness(lp).isEmpty());
		RuleLp looping = rule("p(X) :- p(s(X)).");
		Lp ground = program(List.of(looping), true);
		BinaryRuleLp binary = direct(looping);
		LoopingPair pair = pair(binary);
		assertTrue(new ArgumentModeLp(ground.getMode(), atom("p(X)"), pair).getWitness(ground).isEmpty());
		assertTrue(new ArgumentModeLp(ground.getMode(), atom("q(a)"), pair).getWitness(ground).isEmpty());
		assertTrue(new ArgumentModeLp(new Mode(looping.getHead().getRootSymbol(), List.of()),
				atom("p(a)"), pair).getWitness(ground).isEmpty());
		assertTrue(new ArgumentModeLp(new Mode(looping.getHead().getRootSymbol(), List.of(2)),
				atom("p(a)"), pair).getWitness(ground).isEmpty());
		LoopingPair extended = new LoopingPair(List.of(binary, binary), new SoP(List.of(binary)));
		DerivationWitness extendedWitness = new ArgumentModeLp(ground.getMode(), atom("p(a)"), extended)
				.getWitness(ground).orElseThrow();
		assertEquals(List.of(new WitnessAction(1, "1")), extendedWitness.stem());
		assertEquals(List.of(List.of(new WitnessAction(1, "1"))), extendedWitness.loop());
		assertTrue(new ArgumentModeLp(ground.getMode(), atom("p(a)"), new RecurrentPairLp(binary))
				.getWitness(ground).isEmpty());
	}

	/**
	 * Stops bounded extraction without clearing the caller's interrupt status.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void declinesDeepTermsAndInterruption() throws IOException {
		RuleLp rule = rule("p(X) :- p(X).");
		Lp lp = program(List.of(rule), true);
		BinaryRuleLp binary = direct(rule);
		Term deep = atom("a");
		for (int i = 0; i < 70; i++) deep = new Function(FunctionSymbol.intern("s", 1), List.of(deep));
		Function query = new Function(rule.getHead().getRootSymbol(), List.of(deep));
		assertTrue(new ArgumentModeLp(lp.getMode(), query, pair(binary)).getWitness(lp).isEmpty());
		ArgumentModeLp valid = argument(binary, lp.getMode());
		Thread.currentThread().interrupt();
		try { assertTrue(valid.getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
	}

	/**
	 * Executes a leftmost SLD step with a fresh clause and an occurs-checked MGU.
	 *
	 * @param query the current singleton atom
	 * @param original the input clause
	 * @return the next singleton atom
	 */
	private static Function step(Function query, RuleLp original) {
		BinaryRuleLp fresh = BinaryRuleLp.fromOriginal(original, 0);
		Substitution mgu = new Substitution();
		assertTrue(fresh.getHead().unifyWith(query.deepCopy(), mgu));
		return (Function) fresh.getBody(0).apply(mgu);
	}

	/**
	 * Builds the argument actually justified by a unit looping pair.
	 *
	 * @param binary the tracked rule
	 * @param mode the query mode
	 * @return its mode argument
	 */
	private static ArgumentModeLp argument(BinaryRuleLp binary, Mode mode) {
		LoopingPair pair = pair(binary);
		Function query = pair.provesNonTerminationOf(mode);
		assertNotNull(query);
		return new ArgumentModeLp(mode, query, pair);
	}

	/**
	 * Constructs a unit looping pair with freshly computed positions.
	 *
	 * @param binary the binary rule
	 * @return the looping pair
	 */
	private static LoopingPair pair(BinaryRuleLp binary) {
		return new LoopingPair(List.of(binary), new SoP(List.of(binary)));
	}

	/**
	 * Obtains a direct rule through the real identity-unfolding path.
	 *
	 * @param original the input clause
	 * @return its first-iteration binary lift
	 */
	private static BinaryRuleLp direct(RuleLp original) {
		return (BinaryRuleLp) RuleLpBinaryUnfolder.unfold(original, List.of(), 1).iterator().next();
	}

	/**
	 * Builds an input program for predicate p/1.
	 *
	 * @param rules the clauses in input order
	 * @param ground whether the first argument must be ground
	 * @return the input program
	 */
	private static Lp program(List<RuleLp> rules, boolean ground) {
		return new Lp("unit-loop", rules,
				new Mode(FunctionSymbol.intern("p", 1), ground ? List.of(0) : List.of()));
	}

	/**
	 * Parses a clause with its own variable scope.
	 *
	 * @param text the clause text
	 * @return the clause
	 * @throws IOException if parsing fails
	 */
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}

	/**
	 * Parses an atom with a fresh variable scope.
	 *
	 * @param text the atom text
	 * @return the atom
	 * @throws IOException if parsing fails
	 */
	private static Function atom(String text) throws IOException {
		return (Function) new ParserString().parseTerm(text, new HashMap<>());
	}
}
