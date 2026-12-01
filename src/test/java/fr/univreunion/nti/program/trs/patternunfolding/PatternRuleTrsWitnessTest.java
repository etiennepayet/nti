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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with NTI. If not, see <https://www.gnu.org/licenses/>.
 */

package fr.univreunion.nti.program.trs.patternunfolding;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.argument.ArgumentIclp25;
import fr.univreunion.nti.program.trs.patternunfolding.patternproducer.CorrectPatternRuleTrsProducer;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.program.witness.WitnessJson;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks symbolic pattern export and concrete multi-pass rewrite sequences.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsWitnessTest {
	/**
	 * Exports composed Proposition 9 proofs built from the TRS copies used by
	 * dependency-pair processors, retaining input identities and numbering.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsPatternsBuiltFromCopiedTrs() throws IOException {
		List<RuleTrs> rules = growthRules();
		Trs original = trs(rules);
		for (Trs working : List.of(original.copy(null), original.shallowCopy(),
				original.copy(null).shallowCopy())) {
			List<RuleTrs> copies = new ArrayList<>();
			working.forEach(copies::add);
			assertNotSame(rules.getFirst(), copies.getFirst());
			PatternRuleTrs pattern = growthPattern(copies).deepCopy();
			DerivationWitness exported = witness(pattern, rules);
			assertEquals(witness(growthPattern(rules), rules), exported);
			List<PatternRuleTrsProvenance.Step> steps = pattern.getProvenance().stepsAt(2).orElseThrow();
			assertSame(rules.getFirst(), steps.getFirst().rule());
			assertSame(rules.get(1), steps.get(1).rule());
			assertSame(rules.get(2), steps.get(3).rule());
			PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(pattern, original, 2, term("0")).orElseThrow();
			assertEquals(List.of(1, 2, 2, 3, 4), replay.actions().stream()
					.map(WitnessAction::ruleNumber).toList());
			List<RuleTrs> reversed = new ArrayList<>(rules);
			Collections.reverse(reversed);
			assertEquals(List.of(4, 3, 2, 1), witness(pattern, reversed).loop().stream()
					.map(block -> block.getFirst().ruleNumber()).toList());
		}
	}

	/**
	 * Checks a growing parameter, original numbering, copies and JSON syntax.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsGrowingGroundCounterAndReplaysManyPasses() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs pattern = growthPattern(rules);
		assertEquals(0, pattern.getAlpha());
		assertEquals(1, pattern.getDirectSpecialRuleCoefficients().orElseThrow().k());
		String before = pattern.toString();
		for (PatternRuleTrs copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertSame(pattern.getDirectSpecialRuleCoefficients().orElseThrow(),
					copy.getDirectSpecialRuleCoefficients().orElseThrow());
			DerivationWitness witness = witness(copy, rules);
			assertEquals("h(s(0))", witness.start());
			assertEquals(List.of(List.of(new WitnessAction(1, "any")),
					List.of(new WitnessAction(2, "any")), List.of(new WitnessAction(3, "any")),
					List.of(new WitnessAction(4, "any"))), witness.loop());
			assertTrue(witness.stem().isEmpty());
			assertEquals("root", witness.loopPrefix());
			assertTrue(WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad").contains("(r2,any)"));
			Term current = term(witness.start());
			for (int n = 1; n <= 10; n++) {
				current = pass(current, witness, rules, List.of(1, n, 1, 1));
				assertTrue(current.deepEquals(term("h(" + "s(".repeat(n + 1) + "0" + ")".repeat(n + 1) + ")")));
			}
		}
		List<RuleTrs> reversed = new ArrayList<>(rules);
		Collections.reverse(reversed);
		assertEquals(4, witness(pattern, reversed).loop().getFirst().getFirst().ruleNumber());
		assertEquals(before, pattern.toString());
	}

	/**
	 * Checks infinite chaining through residual substitutions when k is zero.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsVariableGrowthWithoutIncreasingTheParameter() throws IOException {
		List<RuleTrs> rules = new ArrayList<>(growthRules());
		rules.set(2, rule("f(Z,Y) -> g(Y)"));
		PatternRuleTrs pattern = growthPattern(rules);
		assertEquals(0, pattern.getDirectSpecialRuleCoefficients().orElseThrow().k());
		DerivationWitness witness = witness(pattern, rules);
		Term current = term(witness.start());
		for (int i = 1; i <= 6; i++) {
			current = pass(current, witness, rules, List.of(1, 1, 1, 1));
			assertTrue(current.deepEquals(term("h(" + "s(".repeat(i + 1) + "0" + ")".repeat(i + 1) + ")")));
		}
	}

	/**
	 * Handles a zero offset and a first pumping block which must be positive.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void proposition9StartsAtPositiveParameterEvenWhenAlphaIsZero() throws IOException {
		List<RuleTrs> rules = List.of(rule("f(X) -> f(X)"), rule("f(0) -> f(0)"));
		PatternRuleTrs origin = prop9(rules.getFirst(), rules.get(1));
		PatternRuleTrs pattern = pattern("f(0){}{}", "f(0){}{}", origin.getProvenance());
		DerivationWitness witness = witness(pattern, rules);
		assertEquals("f(0)", witness.start());
		assertEquals(2, witness.loop().size());
		assertTrue(pass(term(witness.start()), witness, rules, List.of(1, 1)).deepEquals(term("f(0)")));
	}

	/**
	 * Checks direct ground trivial rules and rejects forged symbolic endpoints.
	 * A forged pattern agrees at n=0 but differs for every positive n.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void finiteAgreementDoesNotCertifyAParameterizedTrace() throws IOException {
		RuleTrs original = rule("f(0) -> f(0)");
		PatternRuleTrs valid = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		assertEquals(1, witness(valid, List.of(original)).loop().size());
		PatternRuleTrs forged = pattern("f(X){X->s(X)}{X->0}", "f(X){X->s(X)}{X->0}",
				PatternRuleTrsProvenance.original(original));
		Trs trs = trs(List.of(original));
		assertTrue(PatternRuleTrsReplay.at(forged, trs, 0, term("0")).isPresent());
		assertTrue(new ArgumentIclp25(forged).getWitness(trs).isEmpty());
	}

	/**
	 * Refuses histories without origins, foreign rule objects and interruption.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesUnsupportedProofsAndOriginalIdentity() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs source = growthPattern(rules);
		PatternRuleTrs unknown = PatternRuleTrs.tryBuild(source.getLeft(), source.getRight(), 0);
		assertTrue(new ArgumentIclp25(unknown).getWitness(trs(rules)).isEmpty());
		assertTrue(new ArgumentIclp25(source).getWitness(null).isEmpty());
		Trs foreign = trs(growthRules());
		assertThrows(IllegalArgumentException.class, () -> new ArgumentIclp25(source).getWitness(foreign));
		Thread.currentThread().interrupt();
		try {
			assertTrue(new ArgumentIclp25(source).getWitness(trs(rules)).isEmpty());
			assertTrue(Thread.currentThread().isInterrupted());
		} finally { assertTrue(Thread.interrupted()); }
	}


	/**
	 * Checks shifted parameters and fixed zero/nonzero pumping phases.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsShiftedAndFixedHistories() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs growth = growthPattern(rules);
		PatternRuleTrs shifted = pattern("h(X){X->s(X)}{X->s(s(0))}",
				"h(X){X->s(X)}{X->s(s(s(0)))}",
				PatternRuleTrsProvenance.shifted(growth.getProvenance(), 2));
		DerivationWitness witness = witness(shifted, rules);
		assertEquals("h(s(s(s(0))))", witness.start());
		assertTrue(pass(term(witness.start()), witness, rules, List.of(1, 3, 1, 1))
				.deepEquals(term("h(s(s(s(s(0)))))")));

		List<RuleTrs> identities = List.of(rule("f(X) -> f(X)"), rule("f(0) -> f(0)"));
		PatternRuleTrsProvenance history = prop9(identities.getFirst(), identities.get(1)).getProvenance();
		PatternRuleTrs zero = pattern("f(0){}{}", "f(0){}{}",
				PatternRuleTrsProvenance.shifted(PatternRuleTrsProvenance.fixed(history, 0), 7));
		assertEquals(List.of(List.of(new WitnessAction(2, "any"))), witness(zero, identities).loop());
		PatternRuleTrs two = pattern("f(0){}{}", "f(0){}{}",
				PatternRuleTrsProvenance.fixed(PatternRuleTrsProvenance.shifted(history, 2), 0));
		DerivationWitness twice = witness(two, identities);
		assertEquals(2, twice.loop().size());
		assertTrue(pass(term(twice.start()), twice, identities, List.of(2, 1)).deepEquals(term("f(0)")));
	}

	/**
	 * Composes a parameterized derivation below an ordinary context.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsCompositionBelowAnOrdinaryPosition() throws IOException {
		List<RuleTrs> rules = new ArrayList<>(growthRules());
		PatternRuleTrs growth = growthPattern(rules);
		RuleTrs wrapping = rule("box(h(X)) -> box(h(X))");
		rules.add(wrapping);
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(wrapping);
		Position position = new Position(0);
		PatternRuleTrs composed = entry.unfoldForwardsWith(growth, position, entry.getRight().get(position), 2);
		assertNotNull(composed);
		DerivationWitness witness = witness(composed, rules);
		assertEquals("box(h(s(0)))", witness.start());
		Term current = term(witness.start());
		for (int n = 1; n <= 5; n++) {
			current = pass(current, witness, rules, List.of(1, 1, n, 1, 1));
			assertTrue(current.deepEquals(term("box(h(" + "s(".repeat(n + 1) + "0" + ")".repeat(n + 1) + "))")));
		}
	}

	/**
	 * Leaves multi-parameter arguments non-exportable.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void declinesMultipleParameters() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs growth = growthPattern(rules);
		SimplePatternTerm left = SimplePatternTerm.tryBuild(growth.getLeft().getBaseTerm(),
				fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution.tryBuild(
						growth.getLeft().buildWeakeningSubstitutions(0).second()));
		SimplePatternTerm right = SimplePatternTerm.tryBuild(growth.getRight().getBaseTerm(),
				fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution.tryBuild(
						growth.getRight().buildWeakeningSubstitutions(0).second()));
		PatternRuleTrs multiple = PatternRuleTrs.tryBuild(left, right, 0, growth.getProvenance());
		assertEquals(2, multiple.getLeft().getArity());
		assertTrue(new ArgumentIclp25(multiple).getWitness(trs(rules)).isEmpty());
	}

	/**
	 * Rejects false Proposition 9 claims, generalized rules and excessive shifts.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsInvalidMacrosGeneralizedRulesAndLimits() throws IOException {
		RuleTrs identity = rule("f(0) -> f(0)");
		PatternRuleTrs forged = pattern("f(0){}{}", "f(0){}{}",
				PatternRuleTrsProvenance.proposition9(identity, identity, new Position(0)));
		assertTrue(new ArgumentIclp25(forged).getWitness(trs(List.of(identity))).isEmpty());
		RuleTrs generalized = rule("f(X) -> f(Y)");
		PatternRuleTrs extraVariable = pattern("f(0){}{}", "f(0){}{}",
				PatternRuleTrsProvenance.original(generalized));
		assertTrue(new ArgumentIclp25(extraVariable).getWitness(trs(List.of(generalized))).isEmpty());

		List<RuleTrs> rules = growthRules();
		PatternRuleTrs growth = growthPattern(rules);
		PatternRuleTrs oversized = PatternRuleTrs.tryBuild(growth.getLeft(), growth.getRight(), 0,
				PatternRuleTrsProvenance.shifted(growth.getProvenance(), Integer.MAX_VALUE));
		assertTrue(new ArgumentIclp25(oversized).getWitness(trs(rules)).isEmpty());
		PatternRuleTrsProvenance deep = growth.getProvenance();
		for (int i = 0; i < 130; i++) deep = PatternRuleTrsProvenance.shifted(deep, 0);
		PatternRuleTrs tooDeep = PatternRuleTrs.tryBuild(growth.getLeft(), growth.getRight(), 0, deep);
		assertTrue(new ArgumentIclp25(tooDeep).getWitness(trs(rules)).isEmpty());
	}

	/**
	 * Replays one pass using the exported rule numbers and existential positions.
	 *
	 * @param source the current ground term
	 * @param witness the exported witness
	 * @param rules the original rules
	 * @param repetitions the repetition count of each block
	 * @return the reached term
	 */
	private static Term pass(Term source, DerivationWitness witness, List<RuleTrs> rules, List<Integer> repetitions) {
		assertTrue(repetitions.getFirst() > 0);
		Term current = source;
		for (int block = 0; block < witness.loop().size(); block++)
			for (int repeat = 0; repeat < repetitions.get(block); repeat++)
				for (WitnessAction action : witness.loop().get(block))
					current = rewrite(current, rules.get(action.ruleNumber() - 1));
		return current;
	}

	/**
	 * Finds a matching occurrence of a fresh original rule.
	 *
	 * @param source the ground source
	 * @param original the selected original rule
	 * @return the rewrite successor
	 */
	private static Term rewrite(Term source, RuleTrs original) {
		RuleTrs rule = original.deepCopy();
		for (Position position : source) {
			Substitution match = new Substitution();
			if (rule.getLeft().isMoreGeneralThan(source.get(position), match))
				return source.replace(position, rule.getRight().apply(match));
		}
		throw new AssertionError("No rewrite with " + rule + " in " + source);
	}

	/**
	 * Constructs an actual unfolded pattern h(s^n(0)) -> h(s^(n+1)(0)).
	 *
	 * @param rules the entry, pumping, closing and return rules
	 * @return the unfolded pattern
	 */
	private static PatternRuleTrs growthPattern(List<RuleTrs> rules) {
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rules.getFirst());
		PatternRuleTrs pump = prop9(rules.get(1), rules.get(2));
		PatternRuleTrs returning = pump.unfoldForwardsWith(
				CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rules.get(3)),
				new Position(), pump.getRight(), 1);
		assertNotNull(returning);
		PatternRuleTrs result = entry.unfoldForwardsWith(returning,
				new Position(), entry.getRight(), 1);
		assertNotNull(result);
		return result;
	}

	/**
	 * Builds a TRS with an unbounded number of pumping steps per cycle.
	 *
	 * @return the original rules
	 * @throws IOException if parsing fails
	 */
	private static List<RuleTrs> growthRules() throws IOException {
		return List.of(rule("h(X) -> f(X,s(X))"), rule("f(s(X),Y) -> f(X,Y)"),
				rule("f(0,Y) -> g(Y)"), rule("g(X) -> h(X)"));
	}

	/**
	 * Produces the first Proposition 9 pattern.
	 *
	 * @param first the pumping rule
	 * @param closing the closing rule
	 * @return the pattern
	 */
	private static PatternRuleTrs prop9(RuleTrs first, RuleTrs closing) {
		return CorrectPatternRuleTrsProducer.collectPatternRulesWithProp9Wst25(first, closing).iterator().next();
	}

	/**
	 * Exports a supported pattern.
	 *
	 * @param pattern the winning pattern
	 * @param rules the original rules
	 * @return the exported witness
	 */
	private static DerivationWitness witness(PatternRuleTrs pattern, List<RuleTrs> rules) {
		return new ArgumentIclp25(pattern).getWitness(trs(rules)).orElseThrow(
				() -> new AssertionError("No witness for " + pattern));
	}

	/**
	 * Parses a pattern rule with shared variables.
	 *
	 * @param left the left pattern text
	 * @param right the right pattern text
	 * @param provenance the proposed history
	 * @return the pattern rule
	 * @throws IOException if parsing fails
	 */
	private static PatternRuleTrs pattern(String left, String right, PatternRuleTrsProvenance provenance) throws IOException {
		ParserString parser = new ParserString();
		Map<String, Variable> variables = new HashMap<>();
		SimplePatternTerm lhs = parser.parseSimplePatternTerm(left, variables);
		SimplePatternTerm rhs = parser.parseSimplePatternTerm(right, variables);
		return PatternRuleTrs.tryBuild(lhs, rhs, 0, provenance);
	}

	/**
	 * Parses an original rule with fresh variables.
	 *
	 * @param text the textual rule
	 * @return the parsed rule
	 * @throws IOException if parsing fails
	 */
	private static RuleTrs rule(String text) throws IOException {
		return new ParserString().parseTrsRule(text, new HashMap<>());
	}

	/**
	 * Parses a ground term.
	 *
	 * @param text the textual term
	 * @return the parsed term
	 * @throws IOException if parsing fails
	 */
	private static Term term(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Wraps original rule objects in a TRS.
	 *
	 * @param rules the original rules
	 * @return the input TRS
	 */
	private static Trs trs(List<RuleTrs> rules) {
		return new Trs("pattern-witness", rules, "FULL");
	}
}
