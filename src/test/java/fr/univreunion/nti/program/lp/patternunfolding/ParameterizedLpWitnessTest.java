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

package fr.univreunion.nti.program.lp.patternunfolding;

import static org.junit.jupiter.api.Assertions.*;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import fr.univreunion.nti.parse.lp.ParserLp;
import fr.univreunion.nti.parse.lp.ScannerLp;
import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.ModeNonTerminationTracker;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.patternunfolding.patternproducer.CorrectPatternRuleLpProducer;
import fr.univreunion.nti.program.pattern.UnaryLinearCertificate;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Checks parameterized extraction against input benchmarks and independent SLD steps.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
@Timeout(30)
class ParameterizedLpWitnessTest {

	/**
	 * Replays both diagonal addition examples with increasing, distinct guard
	 * and arithmetic counts, checking the complete goal list after each pass.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void replaysDiagonalAdditionWithThreeIndependentRecursiveBlocks() throws IOException {
		for (String name : List.of("emmes-nonloop-ex1_2", "emmes-nonloop-ex1_3")) {
			Lp lp = benchmark(name);
			DerivationWitness witness = prove(lp, Verbosity.QUIET).getArgument().getWitness(lp).orElseThrow();
			assertEquals("f(s(0),0)", witness.start());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 0; n < 8; n++) {
				goals = executePass(goals, rules(lp), witness, 1, n, 1, 2 * n + 1, 1, n, 1);
				assertEquals(List.of("f(" + successors(2 * n + 3) + "," + successors(n + 1) + ")"),
						goals.stream().map(Function::toString).toList(), name);
			}
		}
	}

	/**
	 * Checks the affine continuation n becoming 2*n+1 against original clauses,
	 * including nested arithmetic facts and zero-length guard phases.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void replaysUnaryAffineDoublingBenchmarks() throws IOException {
		for (String name : List.of("emmes-nonloop-ex3_1", "emmes-nonloop-ex3_2", "emmes-nonloop-ex3_3",
				"emmes-nonloop-ex3_4", "emmes-nonloop-ex5_1", "emmes-nonloop-ex5_2", "emmes-nonloop-ex5_3")) {
			Lp lp = benchmark(name);
			DerivationWitness witness = prove(lp, Verbosity.QUIET).getArgument().getWitness(lp).orElseThrow();
			assertEquals("f(s(0))", witness.start());
			List<Function> goals = List.of(atom(witness.start()));
			for (int size = 1; size <= 16; size *= 2) {
				int[] counts = switch (name) {
					case "emmes-nonloop-ex3_1", "emmes-nonloop-ex3_2" -> new int[] {1, 0, 1, size - 1, 1};
					case "emmes-nonloop-ex3_3" -> new int[] {1, 0, 1, 0, 1, size - 1, 1};
					case "emmes-nonloop-ex3_4" -> new int[] {1, 0, 1, size - 1, 1, size, 1};
					default -> new int[] {1, size - 1, 1, 0, 1, size, 1};
				};
				goals = executePass(goals, rules(lp), witness, counts);
				assertEquals(List.of("f(" + successors(2 * size) + ")"),
						goals.stream().map(Function::toString).toList(), name);
			}
		}
	}

	/**
	 * Checks diagonal copies, original identities, inconsistent endpoints and
	 * claimed queries before accepting the freshly analyzed unary certificate.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void rechecksDiagonalProvenanceAndPreservesCopies() throws IOException, InterruptedException {
		Lp lp = benchmark("emmes-nonloop-ex1_2");
		PatternRuleLp pattern = firstPattern(lp);
		assertEquals(2, pattern.getLeft().getArity());
		PatternRuleLp diagonal = PatternRuleLp.tryBuild(LpPatternWitnessTerms.diagonal(pattern.getLeft()),
				LpPatternWitnessTerms.diagonal(pattern.getRight()), 0);
		assertEquals(new UnaryLinearCertificate(1, 1), diagonal.getNonTerminationCertificate().orElseThrow());
		String before = pattern.toString();
		DerivationWitness expected = witness(pattern, lp);
		for (PatternRuleLp copy : List.of(pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertEquals(expected, witness(copy, lp));
			assertSame(pattern.derivation(), copy.derivation());
			List<RuleLp> reverse = rules(lp);
			Collections.reverse(reverse);
			DerivationWitness reordered = witness(copy, new Lp("reordered", reverse, lp.getMode()));
			assertEquals(expected.loop().stream().map(b -> b.stream()
					.map(a -> new WitnessAction(reverse.size() + 1 - a.ruleNumber(), "1")).toList()).toList(), reordered.loop());
		}
		Function query = pattern.getNonTerminatingTerm();
		assertTrue(PatternRuleLpWitness.extract(pattern.withDerivation(null), lp, lp.getMode(), query).isEmpty());
		PatternRuleLp wrongSides = new PatternRuleLp(pattern.getRight(), pattern.getLeft(), 0, query, 0, null)
				.withDerivation(pattern.derivation());
		assertTrue(PatternRuleLpWitness.extract(wrongSides, lp, lp.getMode(), query).isEmpty());
		assertTrue(PatternRuleLpWitness.extract(pattern, lp, lp.getMode(), atom("f(0,0)")).isEmpty());
		List<RuleLp> foreign = rules(lp);
		foreign.set(6, rule(foreign.get(6).toString()));
		assertThrows(IllegalArgumentException.class, () -> witness(pattern, new Lp("foreign", foreign, lp.getMode())));
		assertEquals(before, pattern.toString());
	}

	/**
	 * Rejects forged affine coefficients and a non-invariant diagonal, even when
	 * the original multivariate analysis proves nontermination.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void rejectsForgedAffineCertificatesAndNonInvariantDiagonals() throws IOException, InterruptedException {
		Lp doubling = benchmark("emmes-nonloop-ex5_2");
		PatternRuleLp pattern = firstPattern(doubling);
		assertEquals(new UnaryLinearCertificate(2, 1), pattern.getNonTerminationCertificate().orElseThrow());
		PatternRuleLp forged = new PatternRuleLp(pattern.getLeft(), pattern.getRight(), 0,
				pattern.getNonTerminatingTerm(), pattern.getAlpha(), new UnaryLinearCertificate(1, 1))
				.withDerivation(pattern.derivation());
		assertTrue(PatternRuleLpWitness.extract(forged, doubling, doubling.getMode(), pattern.getNonTerminatingTerm()).isEmpty());
		Lp independent = benchmark("emmes-nonloop-ex2_1");
		PatternRuleLp multivariate = firstPattern(independent);
		assertEquals(2, multivariate.getLeft().getArity());
		assertTrue(PatternRuleLpWitness.extract(multivariate, independent, independent.getMode(),
				multivariate.getNonTerminatingTerm()).isEmpty());
		Thread.currentThread().interrupt();
		try { assertTrue(PatternRuleLpWitness.extract(pattern, doubling, doubling.getMode(), pattern.getNonTerminatingTerm()).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertNotNull(witness(pattern, doubling));
	}

	/**
	 * Checks that diagonal arithmetic retains shared substitutions in deferred
	 * suffixes, while complete facts finish before the leftmost recursive call.
	 *
	 * @throws IOException if parsing fails
	 * @throws InterruptedException if unfolding is interrupted
	 */
	@Test
	void preservesSharedPendingSuffixesOnTheDiagonal() throws IOException, InterruptedException {
		Lp original = benchmark("emmes-nonloop-ex1_2");
		List<RuleLp> rules = rules(original);
		rules.set(0, rule("f(X,Y) :- gt(X,Y),plus2(X,X1),plus1(Y,Y1),f(X1,Y1),saved(X,Y)."));
		Lp lp = new Lp("suffix", rules, original.getMode());
		DerivationWitness witness = witness(firstPattern(lp), lp);
		List<Function> goals = List.of(atom(witness.start()));
		for (int n = 0; n < 5; n++) {
			goals = executePass(goals, rules, witness, 1, n, 1, 2 * n + 1, 1, n, 1);
			assertEquals("f(" + successors(2 * n + 3) + "," + successors(n + 1) + ")", goals.getFirst().toString());
			assertEquals("saved(" + successors(2 * n + 1) + "," + successors(n) + ")", goals.get(1).toString());
			assertEquals(n + 2, goals.size());
		}
	}

	/**
	 * Finds the first winning pattern using at most four normal unfolding rounds.
	 *
	 * @param lp the original logic program
	 * @return the first pattern proving its declared mode
	 * @throws InterruptedException if unfolding is interrupted
	 */
	private static PatternRuleLp firstPattern(Lp lp) throws InterruptedException {
		LpPatternUnfolder unfolder = new LpPatternUnfolder(lp);
		for (int iteration = 1; iteration <= 4; iteration++)
			for (PatternRuleLp pattern : unfolder.unfoldNext(iteration))
				if (pattern.provesNonTerminationOf(lp.getMode()) != null) return pattern;
		return fail("No pattern proof within four iterations");
	}

	/**
	 * Executes a concrete pass of the exported blocks using the independent SLD
	 * interpreter and an explicit count for every block.
	 *
	 * @param goals the complete current goal list
	 * @param rules the original clauses in input order
	 * @param witness the exported witness
	 * @param counts the number of executions of each loop block
	 * @return the complete resulting goal list
	 */
	private static List<Function> executePass(List<Function> goals, List<RuleLp> rules,
			DerivationWitness witness, int... counts) {
		assertEquals(witness.loop().size(), counts.length);
		List<Function> current = goals;
		for (int i = 0; i < counts.length; i++)
			for (int j = 0; j < counts[i]; j++) current = execute(current, rules, witness.loop().get(i));
		return current;
	}

	/**
	 * Checks the earlier unary special-rule witness at every verbosity using
	 * independent leftmost replay and immutable source/proof diagnostics.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsIjcarExampleWithIncreasingGuardLengthAtEveryVerbosity() throws IOException {
		for (Verbosity verbosity : Verbosity.values()) {
			Lp lp = benchmark("emmes-nonloop-ex1_1");
			List<RuleLp> rules = rules(lp);
			List<String> sourceBefore = rules.stream().map(RuleLp::toString).toList();
			Proof proof = prove(lp, verbosity);
			String before = proof.toString();
			DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
			assertEquals("f(s(0),0)", witness.start());
			assertEquals(DerivationWitness.Strategy.LEFTMOST, witness.strategy());
			assertEquals(List.of(), witness.stem());
			assertEquals("root", witness.loopPrefix());
			assertEquals(List.of(block(1), block(3), block(2, 5, 4)), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int k = 0; k < 8; k++) {
				goals = execute(goals, rules, witness.loop().get(0));
				for (int i = 0; i < k; i++) goals = execute(goals, rules, witness.loop().get(1));
				goals = execute(goals, rules, witness.loop().get(2));
				assertEquals(List.of("f(" + successors(2 * k + 3) + "," + successors(k + 1) + ")"),
						goals.stream().map(Function::toString).toList());
			}
			assertEquals(before, proof.toString());
			assertEquals(sourceBefore, rules.stream().map(RuleLp::toString).toList());
			assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		}
	}

	/**
	 * Preserves witness availability for the earlier Proposition 2 fixtures.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsRelatedProposition2Benchmarks() throws IOException {
		for (String name : List.of("emmes-nonloop-ex1_5", "emmes-nonloop-ex4_1", "emmes-nonloop-ex4_3",
				"emmes-nonloop-ex4_4", "enger-nonloop-isDNat", "enger-nonloop-isTrueList",
				"enger-nonloop-toOne", "enger-nonloop-unbounded", "enger-nonloop-while-lt")) {
			Lp lp = benchmark(name);
			Proof proof = prove(lp, Verbosity.QUIET);
			assertTrue(proof.getArgument().getWitness(lp).isPresent(), name);
		}
	}

	/**
	 * Replays context-shift guards and preserves all earlier related fixtures.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsContextShiftFactsWithIncreasingGuardLengths() throws IOException {
		Lp lp = benchmark("enger-nonloop-swapX");
		DerivationWitness witness = prove(lp, Verbosity.QUIET).getArgument().getWitness(lp).orElseThrow();
		assertEquals("g(0)", witness.start());
		assertEquals(List.of(block(1), block(3), block(2)), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		for (int k = 0; k < 8; k++) {
			goals = execute(goals, rules(lp), witness.loop().getFirst());
			for (int i = 0; i < k; i++) goals = execute(goals, rules(lp), witness.loop().get(1));
			goals = execute(goals, rules(lp), witness.loop().get(2));
			assertEquals(List.of("g(" + successors(k + 1) + ")"), goals.stream().map(Function::toString).toList());
		}
		for (String name : List.of("emmes-nonloop-ex1_4", "emmes-nonloop-ex4_2",
				"enger-nonloop-swapXY", "enger-nonloop-swapXY2")) {
			Lp related = benchmark(name);
			assertTrue(prove(related, Verbosity.QUIET).getArgument().getWitness(related).isPresent(), name);
		}
	}

	/**
	 * Preserves recipes across copies and numbers clauses by original identity.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesCopiesAndIdentityBasedNumbering() throws IOException {
		Lp lp = benchmark("emmes-nonloop-ex1_1");
		List<RuleLp> rules = rules(lp);
		PatternRuleLp pattern = ijcarPattern(rules);
		for (PatternRuleLp copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertSame(pattern.derivation(), copy.derivation());
			assertEquals(List.of(block(1), block(3), block(2, 5, 4)), witness(copy, lp).loop());
			List<RuleLp> reverse = new ArrayList<>(rules);
			Collections.reverse(reverse);
			Lp reordered = new Lp("reordered", reverse, lp.getMode());
			assertEquals(List.of(block(5), block(3), block(4, 1, 2)), witness(copy, reordered).loop());
		}
		List<RuleLp> foreign = new ArrayList<>(rules);
		foreign.set(2, rule(rules.get(2).toString()));
		assertThrows(IllegalArgumentException.class, () -> witness(pattern, new Lp("foreign", foreign, lp.getMode())));
	}

	/**
	 * Replays composed parameterized prefixes while retaining shared pending suffixes.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesTwoParameterizedPrefixesAndPreservesSuffixes() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- nat(X), q(X), saved(X)."),
				rule("q(X) :- nat(X), p(s(X)), stored(X)."), rule("nat(0)."), rule("nat(s(X)) :- nat(X)."));
		Lp lp = program(rules);
		PatternRuleLp nat = CorrectPatternRuleLpProducer.tryBuildPatternFactWithProp2Iclp25(rules.get(2), rules.get(3));
		assertNotNull(nat);
		PatternRuleLp q = RuleLpPatternUnfolder.unfold(rules.get(1), List.of(nat), 1).stream()
				.filter(r -> r.getRight().getRootSymbol() == lp.getMode().getPredSymbol()).findFirst().orElseThrow();
		PatternRuleLp p = loop(rules.getFirst(), List.of(nat, q), 2, lp.getMode());
		DerivationWitness witness = witness(p.deepCopy(), lp);
		assertEquals(List.of(block(1), block(4), block(3, 2), block(4), block(3)), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		for (int k = 0; k < 6; k++) {
			goals = execute(goals, rules, block(1));
			for (int i = 0; i < k; i++) goals = execute(goals, rules, block(4));
			goals = execute(goals, rules, block(3, 2));
			for (int i = 0; i < k; i++) goals = execute(goals, rules, block(4));
			goals = execute(goals, rules, block(3));
			assertEquals("p(" + successors(k + 1) + ")", goals.getFirst().toString());
			assertEquals("stored(" + successors(k) + ")", goals.get(1).toString());
			assertEquals("saved(" + successors(k) + ")", goals.get(2).toString());
			assertEquals(2 * k + 3, goals.size());
		}
	}

	/**
	 * Expands complete derived facts and preserves unavailable ancestry.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void propagatesParameterizedFactsThroughFiniteDerivedFacts() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- ok(X), p(s(X))."), rule("ok(X) :- nat(X)."),
				rule("nat(0)."), rule("nat(s(X)) :- nat(X)."));
		Lp lp = program(rules);
		PatternRuleLp nat = CorrectPatternRuleLpProducer.tryBuildPatternFactWithProp2Iclp25(rules.get(2), rules.get(3));
		assertNotNull(nat);
		PatternRuleLp ok = RuleLpPatternUnfolder.unfold(rules.get(1), List.of(nat), 1).stream()
				.filter(PatternRuleLp::isFact).findFirst().orElseThrow();
		PatternRuleLp p = loop(rules.getFirst(), List.of(ok.deepCopy()), 2, lp.getMode());
		assertEquals(List.of(block(1, 2), block(4), block(3)), witness(p, lp).loop());
		PatternRuleLp missing = ok.withDerivation(null).deepCopy();
		assertNull(loop(rules.getFirst(), List.of(missing), 2, lp.getMode()).derivation());
	}

	/**
	 * Rejects altered endpoints, inconsistent analysis, missing recipes and wrong modes.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void refusesForgedEndpointsCertificatesAndMissingHistory() throws IOException {
		Lp lp = benchmark("emmes-nonloop-ex1_1");
		PatternRuleLp pattern = ijcarPattern(rules(lp));
		Function query = pattern.getNonTerminatingTerm();
		assertTrue(PatternRuleLpWitness.extract(pattern.withDerivation(null).deepCopy(), lp, lp.getMode(), query).isEmpty());
		PatternRuleLp altered = pattern.deepCopy();
		Variable variable = altered.getLeft().getUpsilon().getVariables().iterator().next();
		assertTrue(variable.unifyWith(atom("foreign")));
		assertTrue(PatternRuleLpWitness.extract(altered, lp, lp.getMode(), query).isEmpty());
		PatternRuleLp forged = new PatternRuleLp(pattern.getLeft(), pattern.getRight(), 1,
				query, pattern.getAlpha() + 1, pattern.getNonTerminationCertificate().orElseThrow())
				.withDerivation(pattern.derivation());
		assertTrue(PatternRuleLpWitness.extract(forged, lp, lp.getMode(), query).isEmpty());
		assertTrue(PatternRuleLpWitness.extract(pattern, lp, lp.getMode(), atom("f(0,0)")).isEmpty());
		assertTrue(PatternRuleLpWitness.extract(pattern, lp, new Mode(query.getRootSymbol(), List.of()), query).isEmpty());
		assertTrue(PatternRuleLpWitness.extract(pattern, lp, lp.getMode(), query).isPresent());
	}

	/**
	 * Rejects invalid producer premises, unifier choices and skipped body atoms.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rechecksProducerPremisesAndUnifierChoices() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- nat(X), p(s(X))."), rule("nat(0)."),
				rule("nat(s(X)) :- nat(X)."), rule("nat(s(X)) :- other(X)."));
		Lp lp = program(rules);
		PatternRuleLp nat = CorrectPatternRuleLpProducer.tryBuildPatternFactWithProp2Iclp25(rules.get(1), rules.get(2));
		assertNotNull(nat);
		PatternRuleLp p = loop(rules.getFirst(), List.of(nat), 1, lp.getMode());
		PatternRuleLp badFact = nat.withProposition2Fact(rules.get(1), rules.get(3));
		assertTrue(PatternRuleLpWitness.extract(loop(rules.getFirst(), List.of(badFact), 1, lp.getMode()),
				lp, lp.getMode(), p.getNonTerminatingTerm()).isEmpty());
		PatternRuleLp badShift = nat.withContextShiftFact(rules.get(1), rules.get(3));
		assertTrue(PatternRuleLpWitness.extract(loop(rules.getFirst(), List.of(badShift), 1, lp.getMode()),
				lp, lp.getMode(), p.getNonTerminatingTerm()).isEmpty());
		assertNull(nat.withProposition2Fact(null, rules.get(2)).derivation());
		assertNull(nat.withContextShiftFact(rules.get(1), null).derivation());
		PatternRuleLpDerivation badChoice = PatternRuleLpDerivation.project(PatternRuleLpDerivation.resolveFact(
				PatternRuleLpDerivation.start(rules.getFirst()), nat.derivation(), 0, 99), 1);
		assertTrue(PatternRuleLpWitness.extract(p.withDerivation(badChoice), lp, lp.getMode(), p.getNonTerminatingTerm()).isEmpty());
		PatternRuleLpDerivation skipped = PatternRuleLpDerivation.project(PatternRuleLpDerivation.resolveFact(
				PatternRuleLpDerivation.start(rules.getFirst()), nat.derivation(), 1, 0), 1);
		assertTrue(PatternRuleLpWitness.extract(p.withDerivation(skipped), lp, lp.getMode(), p.getNonTerminatingTerm()).isEmpty());
	}

	/**
	 * Bounds recursive recipe construction and retains the interrupt flag.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsRecipesAndPreservesInterruption() throws IOException {
		Lp lp = benchmark("emmes-nonloop-ex1_1");
		List<RuleLp> rules = rules(lp);
		PatternRuleLp pattern = ijcarPattern(rules);
		PatternRuleLpDerivation deep = pattern.derivation();
		for (int i = 0; i < 128; i++) deep = PatternRuleLpDerivation.project(deep, 0);
		assertNull(deep);
		Thread.currentThread().interrupt();
		try { assertTrue(PatternRuleLpWitness.extract(pattern, lp, lp.getMode(), pattern.getNonTerminatingTerm()).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertNotNull(witness(pattern, lp));
	}

	/**
	 * Builds the first IJCAR example from its original guard and increment facts.
	 *
	 * @param rules the original clauses in fixture order
	 * @return the first pattern proving the declared mode
	 */
	private static PatternRuleLp ijcarPattern(List<RuleLp> rules) {
		PatternRuleLp gt = CorrectPatternRuleLpProducer.tryBuildPatternFactWithProp2Iclp25(rules.get(1), rules.get(2));
		assertNotNull(gt);
		return loop(rules.getFirst(), List.of(gt, PatternRuleLp.fromOriginalFact(rules.get(3)),
				PatternRuleLp.fromOriginalFact(rules.get(4))), 1, new Mode(rules.getFirst().getHead().getRootSymbol(), List.of(0, 1)));
	}

	/**
	 * Selects the first generated pattern proving the requested mode.
	 *
	 * @param source the clause to unfold
	 * @param candidates the available pattern premises
	 * @param iteration the unfolding iteration
	 * @param mode the mode to prove
	 * @return the first winning pattern
	 */
	private static PatternRuleLp loop(RuleLp source, List<PatternRuleLp> candidates, int iteration, Mode mode) {
		return RuleLpPatternUnfolder.unfold(source, candidates, iteration).stream()
				.filter(r -> r != null && r.provesNonTerminationOf(mode) != null).findFirst().orElseThrow();
	}

	/**
	 * Extracts a witness from the supplied pattern and its claimed query.
	 *
	 * @param pattern the pattern carrying its derivation recipe
	 * @param lp the original input program
	 * @return the verified witness
	 */
	private static DerivationWitness witness(PatternRuleLp pattern, Lp lp) {
		return PatternRuleLpWitness.extract(pattern, lp, lp.getMode(), pattern.getNonTerminatingTerm()).orElseThrow();
	}

	/**
	 * Runs the pattern prover directly, avoiding races with binary unfolding.
	 *
	 * @param lp the original input program
	 * @param verbosity the requested proof verbosity
	 * @return the nontermination proof
	 */
	private static Proof prove(Lp lp, Verbosity verbosity) {
		Proof proof = new LpPatternNonTerminationProver(lp).prove(new AnalysisContext(verbosity, null, true),
				new ModeNonTerminationTracker(lp.getMode())).getProof();
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		return proof;
	}

	/**
	 * Loads an exact LP benchmark fixture with its query declaration.
	 *
	 * @param name the fixture name without its extension
	 * @return the parsed program
	 * @throws IOException if reading or parsing fails
	 */
	private static Lp benchmark(String name) throws IOException {
		try (var stream = ParameterizedLpWitnessTest.class.getResourceAsStream("/lp-parametric-witness/" + name + ".pl")) {
			assertNotNull(stream, name);
			return (Lp) new ParserLp(name, new ScannerLp(new BufferedReader(new InputStreamReader(stream, StandardCharsets.UTF_8)))).parse();
		}
	}

	/**
	 * Collects original clauses without copying their identities.
	 *
	 * @param lp the input program
	 * @return a mutable list in input order
	 */
	private static List<RuleLp> rules(Lp lp) {
		List<RuleLp> rules = new ArrayList<>();
		lp.forEach(rules::add);
		return rules;
	}
	/**
	 * Builds a test program with the ground unary mode p(i).
	 *
	 * @param rules the original clauses
	 * @return the test program
	 */
	private static Lp program(List<RuleLp> rules) { return new Lp("parameterized", rules, new Mode(FunctionSymbol.intern("p", 1), List.of(0))); }
	/**
	 * Parses one ordinary clause with fresh variables.
	 *
	 * @param text the clause syntax
	 * @return the parsed clause
	 * @throws IOException if parsing fails
	 */
	private static RuleLp rule(String text) throws IOException { return new ParserString().parseLpRule(text, new HashMap<>()); }
	/**
	 * Parses an atomic query with fresh variables.
	 *
	 * @param text the term syntax
	 * @return the parsed atomic query
	 * @throws IOException if parsing fails
	 */
	private static Function atom(String text) throws IOException { return (Function) new ParserString().parseTerm(text, new HashMap<>()); }
	/**
	 * Builds a textual Peano numeral.
	 *
	 * @param n the nonnegative number of successor symbols
	 * @return the numeral syntax
	 */
	private static String successors(int n) { return "s(".repeat(n) + "0" + ")".repeat(n); }
	/**
	 * Builds a leftmost action block in original clause order.
	 *
	 * @param numbers the one-based original clause numbers
	 * @return the corresponding actions
	 */
	private static List<WitnessAction> block(int... numbers) {
		List<WitnessAction> actions = new ArrayList<>();
		for (int number : numbers) actions.add(new WitnessAction(number, "1"));
		return actions;
	}

	/**
	 * Interprets original leftmost SLD steps independently of the exporter and
	 * its internal annotations, preserving substitutions across the whole goal list.
	 *
	 * @param goals the complete current goal list
	 * @param rules the original clauses in input order
	 * @param actions the concrete leftmost actions to execute
	 * @return the complete resulting goal list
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
}
