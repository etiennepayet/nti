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
import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.Map;
import java.util.List;
import org.junit.jupiter.api.Test;
import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.lp.*;
import fr.univreunion.nti.program.lp.argument.ArgumentModeLp;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;
import fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport;

/** Exercises the pattern engine independently of competing binary proofs. */
class PatternRuleLpExportTest {
	@Test
	void exportsDirectPatternProofAtEveryVerbosity() throws IOException {
		List<RuleLp> rules = List.of(rule("unused(a)."), rule("p(X) :- p(s(X))."));
		Lp lp = program(rules);
		for (Verbosity verbosity : Verbosity.values()) {
			Proof proof = new LpPatternNonTerminationProver(lp).prove(new AnalysisContext(verbosity, null, true),
					new ModeNonTerminationTracker(lp.getMode())).getProof();
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
			assertEquals("p(0)", witness.start());
			assertEquals(List.of(List.of(new WitnessAction(2, "1"))), witness.loop());
			assertTrue(witness.stem().isEmpty());
			assertEquals("root", witness.loopPrefix());
			assertEquals(DerivationWitness.Strategy.LEFTMOST, witness.strategy());
			Function current = atom(witness.start());
			for (int i = 1; i <= 8; i++) {
				current = resolve(current, rules.get(1));
				assertEquals("p(" + "s(".repeat(i) + "0" + ")".repeat(i) + ")", current.toString());
			}
			assertEquals(before, proof.toString());
		}
	}

	@Test
	void preservesComposedHistoriesCopiesAndOriginalIdentities() throws IOException {
		RuleLp first = rule("p(0) :- q(0).");
		RuleLp second = rule("q(0) :- p(0).");
		PatternRuleLp direct = lift(second);
		PatternRuleLp composed = RuleLpPatternUnfolder.unfold(first, List.of(direct), 2).iterator().next();
		Lp lp = program(List.of(first, second));
		for (PatternRuleLp copy : List.of(composed, composed.deepCopy())) {
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "1"))), witness.loop());
			Function current = atom(witness.start());
			for (int i = 0; i < 6; i++) current = resolve(resolve(current, first), second);
			assertEquals("p(0)", current.toString());
			Lp reordered = program(List.of(second, first));
			assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(1, "1"))),
					argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		Lp foreign = program(List.of(first, rule(second.toString())));
		assertThrows(IllegalArgumentException.class, () -> argument(composed, lp).getWitness(foreign));
	}

	@Test
	void rejectsMissingHistoriesSpecializationAndForgedAnalysis() throws IOException {
		RuleLp source = rule("p(X) :- p(s(X)).");
		Lp lp = program(List.of(source));
		PatternRuleLp tracked = lift(source);
		PatternRuleLp unknown = PatternRuleLp.tryBuild(tracked.getLeft(), tracked.getRight(), 1);
		assertTrue(argument(unknown.deepCopy(), lp).getWitness(lp).isEmpty());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p(0)"), null).getWitness(lp).isEmpty());
		PatternRuleLp specialized = tracked.deepCopy();
		assertTrue(specialized.getLeft().getUpsilon().unifyWith(atom("p(a)")));
		assertTrue(argument(specialized, lp).getWitness(lp).isEmpty());
		PatternRuleLp forged = new PatternRuleLp(tracked.getLeft(), tracked.getRight(), 1,
				atom("p(a)"), tracked.getAlpha() + 1, tracked.getNonTerminationCertificate().orElseThrow())
				.withHistory(tracked.history());
		assertTrue(argument(forged, lp).getWitness(lp).isEmpty());
		assertTrue(new ArgumentModeLp(lp.getMode(), atom("p(a)"), tracked).getWitness(lp).isEmpty());
		assertTrue(argument(tracked, lp).getWitness(lp).isPresent());
	}

	@Test
	void supportsFirstProjectionsAndPreservesInterruption() throws IOException {
		RuleLp source = rule("p(X) :- p(s(X)), waiting(X).");
		Lp lp = program(List.of(source));
		assertTrue(argument(lift(source), lp).getWitness(lp).isPresent());
		RuleLp supported = rule("p(X) :- p(s(X)).");
		Lp valid = program(List.of(supported));
		PatternRuleLp pattern = lift(supported);
		Thread.currentThread().interrupt();
		try { assertTrue(argument(pattern, valid).getWitness(valid).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument(pattern, valid).getWitness(valid).isPresent());
	}

	@Test
	void boundsFiniteHistoriesWithoutLosingOriginalIdentities() throws IOException {
		RuleLp source = rule("p(0) :- p(0).");
		Lp lp = program(List.of(source));
		PatternRuleLpHistory history = PatternRuleLpHistory.original(source, 0);
		for (int i = 1; i < 4096; i++) history = PatternRuleLpHistory.prepend(source, 0, history);
		PatternRuleLp pattern = lift(source).withHistory(history);
		assertEquals(4096, argument(pattern, lp).getWitness(lp).orElseThrow().loop().getFirst().size());
		assertNull(PatternRuleLpHistory.prepend(source, 0, history));
		assertTrue(argument(pattern.withHistory(null).deepCopy(), lp).getWitness(lp).isEmpty());
	}

	/**
	 * The actual pattern prover exports suffix projections. Independent SLD
	 * execution retains every suffix atom and freshens body-only variables.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsFirstProjectionsAndAccumulatesSharedSuffixes() throws IOException {
		RuleLp source = rule("p(X) :- p(s(X)), q(X), local(Y,Y).");
		String originalText = source.toString();
		Lp lp = program(List.of(source));
		for (Verbosity verbosity : Verbosity.values()) {
			Proof proof = new LpPatternNonTerminationProver(lp).prove(new AnalysisContext(verbosity, null, true),
					new ModeNonTerminationTracker(lp.getMode())).getProof();
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			String before = proof.toString();
			DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
			assertEquals("p(0)", witness.start());
			assertTrue(witness.stem().isEmpty());
			assertEquals("root", witness.loopPrefix());
			assertEquals(List.of(List.of(new WitnessAction(1, "1"))), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 1; n <= 8; n++) {
				goals = execute(goals, List.of(source), witness.loop().getFirst());
				assertEquals(1 + 2 * n, goals.size());
				assertEquals("p(" + "s(".repeat(n) + "0" + ")".repeat(n) + ")", goals.getFirst().toString());
				for (int i = 0; i < n; i++) {
					int successors = n - i - 1;
					assertEquals("q(" + "s(".repeat(successors) + "0" + ")".repeat(successors) + ")",
							goals.get(1 + 2 * i).toString());
					Function local = goals.get(2 + 2 * i);
					assertSame(local.getChild(0), local.getChild(1));
					if (i > 0) assertNotSame(goals.get(2).getChild(0), local.getChild(0));
				}
			}
			assertEquals(before, proof.toString());
			assertEquals(witness, proof.getArgument().getWitness(lp).orElseThrow());
		}
		assertEquals(originalText, source.toString());
	}

	/**
	 * Composed first projections preserve suffix order, original identities
	 * and annotations across copies and input reordering.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesAndCopiesFirstProjections() throws IOException {
		List<RuleLp> rules = List.of(rule("p(0) :- q(0), left(0)."), rule("q(0) :- p(0), right(0)."));
		PatternRuleLp composed = RuleLpPatternUnfolder.unfold(rules.get(0), List.of(lift(rules.get(1))), 2)
				.iterator().next();
		Lp lp = program(rules);
		for (PatternRuleLp copy : List.of(composed, composed.deepCopy(), composed.deepCopy(new HashMap<>()))) {
			assertNotNull(copy.history());
			assertSame(composed.history(), copy.history());
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "1"))), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			List<String> expected = new ArrayList<>(List.of("p(0)"));
			for (int i = 0; i < 6; i++) {
				goals = execute(goals, rules, witness.loop().getFirst());
				expected.addAll(1, List.of("right(0)", "left(0)"));
				assertEquals(expected, goals.stream().map(Function::toString).toList());
			}
			Lp reordered = program(List.of(rules.get(1), rules.get(0)));
			assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(1, "1"))),
					argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		Lp foreign = program(List.of(rules.get(0), rule(rules.get(1).toString())));
		assertThrows(IllegalArgumentException.class, () -> argument(composed, lp).getWitness(foreign));
	}

	/**
	 * Projections after an untracked prefix remain unavailable, both through
	 * identity lifting and composition. An unknown continuation stays unknown.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsLaterProjectionsAndUntrackedContinuations() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(s(X)), waiting(X).");
		RuleLp fact = rule("ok(X).");
		PatternRuleLp prefixFact = PatternRuleLp.tryBuildFact(SimplePatternTerm.of(fact.getHead()), 1);
		PatternRuleLp continuation = lift(rule("p(X) :- p(X)."));
		for (List<PatternRuleLp> candidates : List.of(List.of(prefixFact), List.of(prefixFact, continuation))) {
			var unfolded = RuleLpPatternUnfolder.unfold(source, candidates, 2);
			assertFalse(unfolded.isEmpty());
			assertTrue(unfolded.stream().allMatch(pattern -> pattern.history() == null));
		}
		assertNull(PatternRuleLpHistory.original(source, 1));
		assertNull(PatternRuleLpHistory.prepend(source, 1, continuation.history()));
		assertNull(PatternRuleLpHistory.original(fact, 0));
		RuleLp directSource = rule("p(0) :- p(0), waiting(0).");
		PatternRuleLp tracked = lift(directSource);
		PatternRuleLp unknown = PatternRuleLp.tryBuild(tracked.getLeft(), tracked.getRight(), 1);
		PatternRuleLp composed = RuleLpPatternUnfolder.unfold(directSource, List.of(unknown), 2).iterator().next();
		assertNull(composed.deepCopy().history());
		assertTrue(argument(composed, program(List.of(directSource))).getWitness(program(List.of(directSource))).isEmpty());
	}

	/**
	 * Retained annotations cannot conceal an incomplete trace or altered
	 * sharing between a macro's endpoints.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsForgedProjectionHistoriesAndEndpointSharing() throws IOException {
		RuleLp source = rule("p(X) :- p(s(X)), saved(X).");
		Lp lp = program(List.of(source));
		PatternRuleLp valid = lift(source);
		PatternRuleLp unannotated = valid.withHistory(PatternRuleLpHistory.start(source));
		assertTrue(argument(unannotated, lp).getWitness(lp).isEmpty());
		PatternRuleLp changed = valid.deepCopy();
		Function head = (Function) changed.getLeft().getUpsilon();
		Substitution separate = new Substitution();
		separate.addReplace((Variable) head.getChild(0), new Variable());
		changed.getRight().getUpsilon().applyInPlace(separate);
		assertTrue(argument(changed, lp).getWitness(lp).isEmpty());
		assertTrue(argument(valid, lp).getWitness(lp).isPresent());
	}

	/**
	 * Accumulated suffixes count against the full goal-list budget even when
	 * the retained active endpoints stay small.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsAccumulatedPatternSuffixes() throws IOException {
		RuleLp source = rule("p(0) :- p(0), saved(0).");
		Lp lp = program(List.of(source));
		PatternRuleLp valid = lift(source);
		PatternRuleLpHistory history = valid.history();
		assertNotNull(history);
		List<LpDerivationStep> steps = history.steps();
		assertNotNull(steps);
		assertTrue(LpWitnessSupport.replaySteps(Collections.nCopies(8, steps.getFirst()), atom("p(0)")));
		for (int i = 1; i < 2048; i++) history = PatternRuleLpHistory.prepend(source, 0, history);
		assertNotNull(history);
		assertEquals(2048, history.size());
		assertTrue(argument(valid.withHistory(history), lp).getWitness(lp).isEmpty());
		assertTrue(argument(valid, lp).getWitness(lp).isPresent());
	}

	/**
	 * Actual pattern proofs retain original facts, with or without a suffix.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsOriginalFactPrefixesAtEveryVerbosity() throws IOException {
		for (String suffix : List.of("", ", q(X)")) {
			List<RuleLp> rules = List.of(rule("p(X) :- ok(X), p(s(X))" + suffix + "."), rule("ok(X)."));
			Lp lp = program(rules);
			for (Verbosity verbosity : Verbosity.values()) {
				Proof proof = new LpPatternNonTerminationProver(lp).prove(new AnalysisContext(verbosity, null, true),
						new ModeNonTerminationTracker(lp.getMode())).getProof();
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				String before = proof.toString();
				DerivationWitness witness = proof.getArgument().getWitness(lp).orElseThrow();
				assertEquals("p(0)", witness.start());
				assertTrue(witness.stem().isEmpty());
				assertEquals("root", witness.loopPrefix());
				assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "1"))), witness.loop());
				List<Function> goals = List.of(atom(witness.start()));
				for (int n = 1; n <= 8; n++) {
					goals = execute(goals, rules, witness.loop().getFirst());
					assertEquals(suffix.isEmpty() ? 1 : n + 1, goals.size());
					assertEquals("p(" + "s(".repeat(n) + "0" + ")".repeat(n) + ")", goals.getFirst().toString());
					if (!suffix.isEmpty()) assertEquals("q(" + "s(".repeat(n - 1) + "0" + ")".repeat(n - 1) + ")",
							goals.get(1).toString());
				}
				assertEquals(before, proof.toString());
			}
		}
	}

	/**
	 * Multiple fresh fact applications propagate shared bindings to every goal.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesFactSubstitutionsCopiesAndOriginalIdentities() throws IOException {
		List<RuleLp> rules = List.of(rule("p(X) :- move(X,Y), next(Y,Z), p(Z), saved(X,Y,Z), local(W,W)."),
				rule("move(X,s(X))."), rule("next(X,s(X))."));
		PatternRuleLp fact = PatternRuleLp.fromOriginalFact(rules.get(1));
		Lp lp = program(rules);
		PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(rules.get(0), List.of(fact.deepCopy(), PatternRuleLp.fromOriginalFact(rules.get(2))), 1).stream()
				.filter(candidate -> candidate.provesNonTerminationOf(lp.getMode()) != null).findFirst().orElseThrow();
		for (PatternRuleLp copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "1"),
					new WitnessAction(3, "1"))), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 1; n <= 6; n++) {
				goals = execute(goals, rules, witness.loop().getFirst());
				assertEquals(1 + 2 * n, goals.size());
				String x = "s(".repeat(2 * n - 2) + "0" + ")".repeat(2 * n - 2);
				assertEquals("p(s(s(" + x + ")))", goals.getFirst().toString());
				assertEquals("saved(" + x + ",s(" + x + "),s(s(" + x + ")))", goals.get(1).toString());
				Function local = goals.get(2);
				assertSame(local.getChild(0), local.getChild(1));
				if (n > 1) assertNotSame(local.getChild(0), goals.get(4).getChild(0));
			}
			Lp reordered = program(List.of(rules.get(2), rules.get(0), rules.get(1)));
			assertEquals(List.of(List.of(new WitnessAction(2, "1"), new WitnessAction(3, "1"),
					new WitnessAction(1, "1"))), argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		Lp foreign = program(List.of(rules.get(0), rule("move(X,s(X))."), rules.get(2)));
		assertThrows(IllegalArgumentException.class, () -> argument(pattern, lp).getWitness(foreign));
		assertSame(fact.history(), fact.deepCopy().history());
		PatternRuleLp forged = new PatternRuleLp(pattern.getLeft(), pattern.getRight(), 1,
				pattern.getNonTerminatingTerm(), pattern.getAlpha(),
				lift(rule("p(X) :- p(s(X)).")).getNonTerminationCertificate().orElseThrow())
				.withHistory(pattern.history());
		assertTrue(argument(forged, lp).getWitness(lp).isEmpty());
	}

	/**
	 * Both prefix-bearing macros retain fact scopes and suffix order on composition.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesOriginalFactPrefixesAndPendingSuffixes() throws IOException {
		List<RuleLp> rules = List.of(rule("p(0) :- ok(0), q(0), left(0)."),
				rule("q(0) :- ok(0), p(0), right(0)."), rule("ok(X)."));
		PatternRuleLp fact = PatternRuleLp.fromOriginalFact(rules.get(2));
		PatternRuleLp continuation = RuleLpPatternUnfolder.unfold(rules.get(1), List.of(fact), 1).stream()
				.filter(candidate -> candidate.getRight().getRootSymbol() == rules.getFirst().getHead().getRootSymbol())
				.findFirst().orElseThrow();
		PatternRuleLp composed = RuleLpPatternUnfolder.unfold(rules.get(0), List.of(fact, continuation), 2)
				.iterator().next();
		Lp lp = program(rules);
		for (PatternRuleLp copy : List.of(composed, composed.deepCopy())) {
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(3, "1"),
					new WitnessAction(2, "1"), new WitnessAction(3, "1"))), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			List<String> expected = new ArrayList<>(List.of("p(0)"));
			for (int n = 0; n < 6; n++) {
				goals = execute(goals, rules, witness.loop().getFirst());
				expected.addAll(1, List.of("right(0)", "left(0)"));
				assertEquals(expected, goals.stream().map(Function::toString).toList());
			}
		}
	}

	/**
	 * Progress copies retain exact prefix positions; missing origins stay missing.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesProgressAndDeclinesSkippedOrUntrackedFacts() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(s(X)), saved(X).");
		RuleLp originalFact = rule("ok(X).");
		PatternRuleLp fact = PatternRuleLp.fromOriginalFact(originalFact);
		PatternRuleLpInProgress start = PatternRuleLpInProgress.fromOriginal(source);
		PatternRuleLpInProgress progress = start.afterFact(start.getPatternSubstitution(), fact, 0, 0);
		for (PatternRuleLpInProgress copy : List.of(progress, progress.deepCopy(), progress.deepCopy(new HashMap<>()))) {
			assertSame(progress.history(), copy.history());
			assertEquals(1, copy.resolvedPrefix());
			PatternRuleLpHistory projected = copy.project(1, 3);
			assertNotNull(projected);
			assertNull(copy.project(0, 3));
			assertNull(copy.project(2, 3));
			assertTrue(LpWitnessSupport.replaySteps(projected.steps(), atom("p(0)")));
		}
		assertNull(start.afterFact(start.getPatternSubstitution(), fact, 1, 0).history());
		assertNull(new PatternRuleLpInProgress(0).afterFact(start.getPatternSubstitution(), fact, 0, 0).history());
		RuleLp producer = rule("ok(X) :- base(X).");
		PatternRuleLp derived = RuleLpPatternUnfolder.unfold(producer,
				List.of(PatternRuleLp.fromOriginalFact(rule("base(X)."))), 1).stream()
				.filter(PatternRuleLp::isFact).findFirst().orElseThrow();
		assertNotNull(derived.history());
		assertEquals(2, derived.history().size());
		assertNotNull(start.afterFact(start.getPatternSubstitution(), derived, 0, 1).history());
		assertNull(start.afterFact(start.getPatternSubstitution(), derived.withHistory(null).deepCopy(), 0, 1).history());
		assertNull(PatternRuleLp.fromOriginalFact(UnfoldedRuleLp.fact(originalFact.getHead(), 0)).history());
		assertThrows(IllegalArgumentException.class, () -> PatternRuleLp.fromOriginalFact(source));
	}

	/**
	 * Nested derived facts resolve several subgoals, propagate shared bindings,
	 * and freshen local variables on every pass. Copies retain input identities.
	 */
	@Test
	void exportsNestedDerivedFactsWithSharedVariablesAndCopies() throws IOException {
		List<RuleLp> rules = List.of(
				rule("p(X) :- move(X,Y), p(Y), saved(X,Y), local(Z,Z)."),
				rule("move(X,Y) :- step(X,T), step(T,Y)."),
				rule("step(X,Y) :- base(X,Y)."), rule("base(X,s(X))."));
		List<String> before = rules.stream().map(RuleLp::toString).toList();
		PatternRuleLp step = deriveFact(rules.get(2), List.of(PatternRuleLp.fromOriginalFact(rules.get(3))), 1);
		PatternRuleLp move = deriveFact(rules.get(1), List.of(step.deepCopy()), 2);
		assertEquals(5, move.history().size());
		Lp lp = program(rules);
		PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(rules.getFirst(), List.of(move.deepCopy()), 3).stream()
				.filter(candidate -> candidate.provesNonTerminationOf(lp.getMode()) != null).findFirst().orElseThrow();
		for (PatternRuleLp copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertSame(pattern.history(), copy.history());
			DerivationWitness witness = argument(copy, lp).getWitness(lp).orElseThrow();
			assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "1"),
					new WitnessAction(3, "1"), new WitnessAction(4, "1"),
					new WitnessAction(3, "1"), new WitnessAction(4, "1"))), witness.loop());
			List<Function> goals = List.of(atom(witness.start()));
			for (int n = 1; n <= 6; n++) {
				goals = execute(goals, rules, witness.loop().getFirst());
				assertEquals(1 + 2 * n, goals.size());
				String x = "s(".repeat(2 * n - 2) + "0" + ")".repeat(2 * n - 2);
				assertEquals("p(s(s(" + x + ")))", goals.getFirst().toString());
				assertEquals("saved(" + x + ",s(s(" + x + ")))", goals.get(1).toString());
				assertSame(goals.get(2).getChild(0), goals.get(2).getChild(1));
				if (n > 1) assertNotSame(goals.get(2).getChild(0), goals.get(4).getChild(0));
			}
			Lp reordered = program(List.of(rules.get(3), rules.get(2), rules.get(1), rules.get(0)));
			assertEquals(List.of(List.of(new WitnessAction(4, "1"), new WitnessAction(3, "1"),
					new WitnessAction(2, "1"), new WitnessAction(1, "1"),
					new WitnessAction(2, "1"), new WitnessAction(1, "1"))),
					argument(copy, lp).getWitness(reordered).orElseThrow().loop());
		}
		Lp foreign = program(List.of(rules.get(0), rules.get(1), rules.get(2), rule("base(X,s(X)).")));
		assertThrows(IllegalArgumentException.class, () -> argument(pattern, lp).getWitness(foreign));
		assertEquals(before, rules.stream().map(RuleLp::toString).toList());
	}

	/** Derived fact histories survive composition of two macros with suffixes. */
	@Test
	void composesDerivedFactPrefixes() throws IOException {
		List<RuleLp> rules = List.of(rule("p(0) :- ok(0), q(0), left(0)."),
				rule("q(0) :- ok(0), p(0), right(0)."), rule("ok(X) :- base(X)."), rule("base(X)."));
		PatternRuleLp fact = deriveFact(rules.get(2), List.of(PatternRuleLp.fromOriginalFact(rules.get(3))), 1);
		PatternRuleLp continuation = RuleLpPatternUnfolder.unfold(rules.get(1), List.of(fact), 2).stream()
				.filter(candidate -> candidate.getRight().getRootSymbol() == rules.getFirst().getHead().getRootSymbol())
				.findFirst().orElseThrow();
		PatternRuleLp composed = RuleLpPatternUnfolder.unfold(rules.getFirst(), List.of(fact, continuation), 3)
				.iterator().next();
		Lp lp = program(rules);
		DerivationWitness witness = argument(composed.deepCopy(), lp).getWitness(lp).orElseThrow();
		assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(3, "1"),
				new WitnessAction(4, "1"), new WitnessAction(2, "1"), new WitnessAction(3, "1"),
				new WitnessAction(4, "1"))), witness.loop());
		List<Function> goals = List.of(atom(witness.start()));
		List<String> expected = new ArrayList<>(List.of("p(0)"));
		for (int n = 0; n < 6; n++) {
			goals = execute(goals, rules, witness.loop().getFirst());
			expected.addAll(1, List.of("right(0)", "left(0)"));
			assertEquals(expected, goals.stream().map(Function::toString).toList());
		}
	}

	/**
	 * A fact scope must resolve all its own goals and none of its caller's goals.
	 * Forged endpoints cannot justify a generic loop from a single successful pass.
	 */
	@Test
	void rejectsIncompleteProjectedAndOverconsumingDerivedFacts() throws IOException {
		RuleLp source = rule("p(X) :- ok(X), p(s(X)), saved(X).");
		RuleLp producer = rule("ok(X) :- base(X).");
		RuleLp base = rule("base(X).");
		PatternRuleLp validFact = deriveFact(producer, List.of(PatternRuleLp.fromOriginalFact(base)), 1);
		PatternRuleLpHistory complete = validFact.history();
		PatternRuleLpHistory projection = PatternRuleLpHistory.original(rule("ok(X) :- base(X), pending(X)."), 0);
		List<PatternRuleLpHistory> invalid = List.of(
				PatternRuleLpHistory.start(producer),
				PatternRuleLpHistory.compose(complete, PatternRuleLpHistory.start(rule("p(X)."))),
				projection,
				PatternRuleLpHistory.compose(projection, PatternRuleLpHistory.start(base)),
				PatternRuleLpHistory.afterFact(PatternRuleLpHistory.start(producer),
						PatternRuleLp.fromOriginalFact(rule("wrong(X)."))),
				PatternRuleLpHistory.start(rule("ok(0).")));
		Lp lp = program(List.of(source, producer, base));
		for (PatternRuleLpHistory history : invalid) {
			PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(source,
					List.of(validFact.withHistory(history).deepCopy()), 2).stream()
					.filter(candidate -> candidate.provesNonTerminationOf(lp.getMode()) != null).findFirst().orElseThrow();
			assertTrue(argument(pattern, lp).getWitness(lp).isEmpty());
		}
		PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(source, List.of(validFact), 2).stream()
				.filter(candidate -> candidate.provesNonTerminationOf(lp.getMode()) != null).findFirst().orElseThrow();
		assertTrue(argument(pattern, lp).getWitness(lp).isPresent());
	}

	/** Nested scope expansion remains iterative and counts every original action. */
	@Test
	void boundsDeepDerivedFactHistoriesAndPreservesInterruption() throws IOException {
		RuleLp source = rule("p(0) :- ok(0), p(0).");
		RuleLp producer = rule("ok(0) :- ok(0).");
		RuleLp base = rule("ok(0).");
		PatternRuleLp fact = PatternRuleLp.fromOriginalFact(base);
		for (int i = 1; i < 4095; i++)
			fact = fact.withHistory(PatternRuleLpHistory.afterFact(PatternRuleLpHistory.start(producer), fact));
		assertEquals(4095, fact.history().size());
		Lp lp = program(List.of(source, producer, base));
		PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(source, List.of(fact), 1).stream()
				.filter(candidate -> candidate.provesNonTerminationOf(lp.getMode()) != null).findFirst().orElseThrow();
		assertEquals(4096, argument(pattern, lp).getWitness(lp).orElseThrow().loop().getFirst().size());
		PatternRuleLp oversized = fact.withHistory(PatternRuleLpHistory.afterFact(PatternRuleLpHistory.start(producer), fact));
		assertNull(PatternRuleLpHistory.afterFact(PatternRuleLpHistory.start(source), oversized));
		Thread.currentThread().interrupt();
		try { assertTrue(argument(pattern, lp).getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument(pattern, lp).getWitness(lp).isPresent());
	}

	/** Returns a complete fact from an actual unfolding step. */
	private static PatternRuleLp deriveFact(RuleLp source, List<PatternRuleLp> facts, int iteration) {
		return RuleLpPatternUnfolder.unfold(source, facts, iteration).stream()
				.filter(PatternRuleLp::isFact).findFirst().orElseThrow();
	}

	/**
	 * Original facts count towards the action budget; invalid traces fail closed.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsFactHistoriesAndRejectsForgedPrefixOrigins() throws IOException {
		RuleLp source = rule("p(0) :- ok(0), p(0).");
		RuleLp originalFact = rule("ok(X).");
		PatternRuleLp fact = PatternRuleLp.fromOriginalFact(originalFact);
		PatternRuleLp pattern = RuleLpPatternUnfolder.unfold(source, List.of(fact), 1).stream()
				.filter(candidate -> candidate.provesNonTerminationOf(program(List.of(source, originalFact)).getMode()) != null)
				.findFirst().orElseThrow();
		PatternRuleLpHistory unit = pattern.history();
		assertNotNull(unit);
		PatternRuleLpHistory history = unit;
		for (int n = 1; n < 2048; n++) history = PatternRuleLpHistory.compose(history, unit);
		assertNotNull(history);
		assertEquals(4096, history.size());
		assertNull(PatternRuleLpHistory.compose(history, unit));
		Lp lp = program(List.of(source, originalFact));
		assertEquals(4096, argument(pattern.withHistory(history), lp).getWitness(lp).orElseThrow().loop().getFirst().size());
		PatternRuleLpHistory wrong = PatternRuleLpHistory.afterFact(PatternRuleLpHistory.start(source),
				PatternRuleLp.fromOriginalFact(rule("other(X).")));
		assertTrue(argument(pattern.withHistory(wrong), lp).getWitness(lp).isEmpty());
		assertTrue(argument(pattern.withHistory(PatternRuleLpHistory.start(source)), lp).getWitness(lp).isEmpty());
		Thread.currentThread().interrupt();
		try { assertTrue(argument(pattern, lp).getWitness(lp).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(argument(pattern, lp).getWitness(lp).isPresent());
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

	private static PatternRuleLp lift(RuleLp rule) {
		return RuleLpPatternUnfolder.unfold(rule, List.of(), 1).iterator().next();
	}
	private static ArgumentModeLp argument(PatternRuleLp pattern, Lp lp) {
		Function query = pattern.provesNonTerminationOf(lp.getMode());
		assertNotNull(query);
		return new ArgumentModeLp(lp.getMode(), query, pattern);
	}
	private static Function resolve(Function query, RuleLp source) {
		var copies = new HashMap<fr.univreunion.nti.term.Term, fr.univreunion.nti.term.Term>();
		Function head = (Function) source.getHead().deepCopy(copies);
		Function body = (Function) source.getBody(0).deepCopy(copies);
		Substitution mgu = new Substitution();
		assertTrue(head.unifyWith(query.deepCopy(), mgu));
		return (Function) body.apply(mgu);
	}
	private static Lp program(List<RuleLp> rules) {
		return new Lp("patterns", rules, new Mode(FunctionSymbol.intern("p", 1), List.of(0)));
	}
	private static RuleLp rule(String text) throws IOException {
		return new ParserString().parseLpRule(text, new HashMap<>());
	}
	private static Function atom(String text) throws IOException {
		return (Function) new ParserString().parseTerm(text, new HashMap<>());
	}
}
