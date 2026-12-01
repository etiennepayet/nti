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
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks double context-shift histories, symbolic export and original-rule replay.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsTwoContextShiftsWitnessTest {
	/**
	 * Checks unequal powers, residual sharing, exact step order and input
	 * identities after ordinary rule copies and both pattern-copy APIs.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void replaysBothReductionsAndClosingWithUnequalPowers() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(A,A) -> q(A)"),
				rule("p(s(s(X)),Y) -> p(X,Y)"), rule("p(X,s(s(s(Y)))) -> p(X,Y)"));
		PatternRuleTrs macro = shifts(rules.stream().map(rule -> rule.deepCopy().deepCopy()).toList());
		String before = macro.toString();
		for (PatternRuleTrs copy : List.of(macro, macro.deepCopy(), macro.deepCopy(new HashMap<>()))) {
			assertSame(macro.getProvenance(), copy.getProvenance());
			for (int n : List.of(0, 1, 3)) {
				PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(copy, trs(rules), n, term("a")).orElseThrow();
				assertTrue(replay.source().deepEquals(term("p(" + power(2 * n, "a") + "," + power(3 * n, "a") + ")")));
				assertTrue(replay.target().deepEquals(term("q(a)")));
				assertEquals(2 * n + 1, replay.actions().size());
				assertTrue(replay.actions().subList(0, n).stream()
						.allMatch(action -> action.equals(new WitnessAction(2, "root"))));
				assertTrue(replay.actions().subList(n, 2 * n).stream()
						.allMatch(action -> action.equals(new WitnessAction(3, "root"))));
				assertEquals(new WitnessAction(1, "root"), replay.actions().getLast());
			}
		}
		List<PatternRuleTrsProvenance.Step> steps = macro.getProvenance().stepsAt(1).orElseThrow();
		assertSame(rules.get(1), steps.getFirst().rule());
		assertSame(rules.get(2), steps.get(1).rule());
		assertSame(rules.getFirst(), steps.getLast().rule());
		assertEquals(before, macro.toString());
	}

	/**
	 * Exports an actual forward composition, retaining input numbering through
	 * deep/shallow TRS copies, and independently replays successive growth passes.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsComposedGrowthFromWorkingTrsCopies() throws IOException {
		List<RuleTrs> rules = growthRules();
		Trs original = trs(rules);
		for (Trs working : List.of(original.copy(null), original.shallowCopy(), original.copy(null).shallowCopy())) {
			List<RuleTrs> copies = new ArrayList<>();
			working.forEach(copies::add);
			PatternRuleTrs pattern = growth(copies).deepCopy();
			DerivationWitness exported = witness(pattern, rules);
			assertEquals("h(s(0))", exported.start());
			assertEquals(List.of(1, 3, 4, 2, 5), exported.loop().stream()
					.map(block -> block.getFirst().ruleNumber()).toList());
			assertTrue(exported.stem().isEmpty());
			assertEquals("root", exported.loopPrefix());
			Term current = term(exported.start());
			for (int n = 1; n <= 8; n++) {
				current = pass(current, exported, rules, List.of(1, n, n, 1, 1));
				assertTrue(current.deepEquals(term("h(" + power(n + 1, "0") + ")")));
			}
			List<RuleTrs> reversed = rules.reversed();
			assertEquals(List.of(5, 3, 2, 4, 1), witness(pattern, reversed).loop().stream()
					.map(block -> block.getFirst().ruleNumber()).toList());
		}
	}

	/**
	 * Prefixes both reductions and the closure when composing under another
	 * ordinary context; all three macro phases remain at the same occurrence.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesBelowNestedOrdinaryContexts() throws IOException {
		List<RuleTrs> core = growthRules();
		RuleTrs enclosing = rule("wrap(h(X)) -> wrap(h(X))");
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(enclosing);
		PatternRuleTrs pattern = entry.unfoldForwardsWith(growth(core), new Position(0),
				entry.getRight().get(new Position(0)), 3);
		assertNotNull(pattern);
		List<RuleTrs> rules = new ArrayList<>(core);
		rules.add(enclosing);
		PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(pattern, trs(rules), 2, term("0")).orElseThrow();
		assertEquals(List.of(new WitnessAction(6, "root"), new WitnessAction(1, "1"),
				new WitnessAction(3, "1.1"), new WitnessAction(3, "1.1"),
				new WitnessAction(4, "1.1"), new WitnessAction(4, "1.1"),
				new WitnessAction(2, "1.1"), new WitnessAction(5, "1")), replay.actions());
		DerivationWitness exported = witness(pattern, rules);
		assertTrue(pass(term(exported.start()), exported, rules, List.of(1, 1, 1, 1, 1, 1))
				.deepEquals(term("wrap(h(s(s(0))))")));
	}

	/**
	 * Applies the same index shift to both reductions and checks fixed-zero
	 * omission of both blocks as well as a positive fixed loop.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsShiftedAndFixedParameters() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs shifted = pattern("h(X){X->s(X)}{X->s(s(0))}",
				"h(X){X->s(X)}{X->s(s(s(0)))}", PatternRuleTrsProvenance.shifted(growth(rules).getProvenance(), 2));
		DerivationWitness exported = witness(shifted, rules);
		assertEquals("h(s(s(s(0))))", exported.start());
		assertTrue(pass(term(exported.start()), exported, rules, List.of(1, 3, 3, 1, 1))
				.deepEquals(term("h(s(s(s(s(0)))))")));
		List<RuleTrs> loop = List.of(rule("p(A,B) -> p(s(s(A)),s(s(B)))"),
				rule("p(s(X),Y) -> p(X,Y)"), rule("p(X,s(Y)) -> p(X,Y)"));
		for (int n : List.of(0, 2)) {
			String left = "p(X,Y){}{}";
			String right = "p(s(s(X)),s(s(Y))){}{}";
			if (n > 0) {
				left = "p(X,Y){}{X->s(s(0)),Y->s(s(0))}";
				right = left;
			}
			PatternRuleTrs fixed = pattern(left, right, PatternRuleTrsProvenance.fixed(shifts(loop).getProvenance(), n));
			assertTrue(fixed.getSpecialRuleCertificate().isPresent(), fixed::toString);
			DerivationWitness witness = witness(fixed, loop);
			assertEquals(n == 0 ? 1 : 3, witness.loop().size());
			List<Integer> counts = n == 0 ? List.of(1) : List.of(2, 2, 1);
			assertTrue(pass(term(witness.start()), witness, loop, counts).deepEquals(term("p(s(s(0)),s(s(0)))")));
		}
		String identity = "p(s(s(X)),s(s(Y))){}{}";
		PatternRuleTrs unrecognized = pattern(identity, identity,
				PatternRuleTrsProvenance.fixed(shifts(loop).getProvenance(), 2));
		assertTrue(unrecognized.getSpecialRuleCertificate().isEmpty());
		assertTrue(PatternRuleTrsReplay.at(unrecognized, trs(loop), 1, term("0")).isPresent());
		assertTrue(new ArgumentIclp25(unrecognized).getWitness(trs(loop)).isEmpty());
	}

	/**
	 * Rejects a claimed identity that agrees only at zero, even though the
	 * claimed pattern itself satisfies the special-rule criterion.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void finiteAgreementDoesNotCertifyBothReductions() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(A,B) -> p(A,B)"),
				rule("p(s(X),Y) -> p(X,Y)"), rule("p(X,s(Y)) -> p(X,Y)"));
		String side = "p(X,X){X->s(X)}{X->0}";
		PatternRuleTrs forged = pattern(side, side, shifts(rules).getProvenance());
		assertTrue(forged.getSpecialRuleCertificate().isPresent());
		assertTrue(PatternRuleTrsReplay.at(forged, trs(rules), 0, term("0")).isPresent());
		assertTrue(PatternRuleTrsReplay.at(forged, trs(rules), 1, term("0")).isEmpty());
		assertTrue(new ArgumentIclp25(forged).getWitness(trs(rules)).isEmpty());
	}

	/**
	 * Rejects swapped or duplicated reduction roles after independently
	 * reconstructing the schema, and preserves strict original-rule identity.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsForgedMacrosAndForeignOrigins() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs valid = growth(rules);
		for (PatternRuleTrsProvenance macro : List.of(
				PatternRuleTrsProvenance.twoContextShifts(rules.get(3), rules.get(2), rules.get(1)),
				PatternRuleTrsProvenance.twoContextShifts(rules.get(2), rules.get(2), rules.get(1)))) {
			PatternRuleTrs forged = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 2,
					composedHistory(rules, macro));
			assertTrue(new ArgumentIclp25(forged).getWitness(trs(rules)).isEmpty());
		}
		Trs foreign = trs(growthRules());
		assertThrows(IllegalArgumentException.class, () -> new ArgumentIclp25(valid).getWitness(foreign));
	}

	/**
	 * Bounds both repetitions together and stops cleanly on overflow-sized
	 * offsets or interruption, without clearing the interruption flag.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsCombinedTraceAndPreservesInterruption() throws IOException {
		List<RuleTrs> rules = growthRules();
		PatternRuleTrs macro = shifts(rules.subList(1, 4));
		assertEquals(4_095, macro.getProvenance().stepsAt(2_047).orElseThrow().size());
		assertTrue(macro.getProvenance().stepsAt(2_048).isEmpty());
		PatternRuleTrs valid = growth(rules);
		assertTrue(PatternRuleTrsProvenance.shifted(macro.getProvenance(), Integer.MAX_VALUE).stepsAt(1).isEmpty());
		PatternRuleTrs oversized = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 2,
				PatternRuleTrsProvenance.shifted(valid.getProvenance(), Integer.MAX_VALUE));
		assertTrue(new ArgumentIclp25(oversized).getWitness(trs(rules)).isEmpty());
		Thread.currentThread().interrupt();
		try {
			assertTrue(macro.getProvenance().stepsAt(2).isEmpty());
			assertTrue(new ArgumentIclp25(valid).getWitness(trs(rules)).isEmpty());
			assertTrue(Thread.currentThread().isInterrupted());
		} finally { assertTrue(Thread.interrupted()); }
	}

	/**
	 * Builds a growing counter whose copied values are consumed by both reductions.
	 *
	 * @return the entry, closing, first reduction, second reduction and return rules
	 * @throws IOException if parsing fails
	 */
	private static List<RuleTrs> growthRules() throws IOException {
		return List.of(rule("h(X) -> box(p(X,X),X)"), rule("p(0,0) -> done"),
				rule("p(s(X),Y) -> p(X,Y)"), rule("p(X,s(Y)) -> p(X,Y)"),
				rule("box(done,X) -> h(s(X))"));
	}

	/**
	 * Actually unfolds an entry with a double-shift macro and the return rule.
	 *
	 * @param rules the five rules of the growing counter
	 * @return the composed special pattern
	 */
	private static PatternRuleTrs growth(List<RuleTrs> rules) {
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rules.getFirst());
		PatternRuleTrs middle = entry.unfoldForwardsWith(shifts(rules.subList(1, 4)),
				new Position(0), entry.getRight().get(new Position(0)), 1);
		assertNotNull(middle);
		PatternRuleTrs result = middle.unfoldForwardsWith(
				CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rules.getLast()), new Position(), middle.getRight(), 2);
		assertNotNull(result);
		assertTrue(result.getSpecialRuleCertificate().isPresent(), result::toString);
		return result;
	}

	/**
	 * Builds the entry/macro/return history with a supplied proposed macro.
	 *
	 * @param rules the original rules
	 * @param macro the proposed double-shift history
	 * @return the complete proposed history
	 */
	private static PatternRuleTrsProvenance composedHistory(List<RuleTrs> rules, PatternRuleTrsProvenance macro) {
		return PatternRuleTrsProvenance.unfold(PatternRuleTrsProvenance.unfold(
				PatternRuleTrsProvenance.original(rules.getFirst()), macro, new Position(0)),
				PatternRuleTrsProvenance.original(rules.getLast()), new Position());
	}

	/**
	 * Produces a double-shift pattern, keeping the closing rule first in the input.
	 *
	 * @param rules the closing, first reduction and second reduction rules
	 * @return the generated macro
	 */
	private static PatternRuleTrs shifts(List<RuleTrs> rules) {
		PatternRuleTrs result = CorrectPatternRuleTrsProducer.tryBuildPatternRuleFromTwoContextShifts(
				rules.getFirst(), rules.get(1), rules.get(2));
		assertNotNull(result);
		return result;
	}

	/**
	 * Replays exported singleton blocks using fresh original rules and a matching
	 * occurrence, independently of the producer and symbolic replay machinery.
	 *
	 * @param source the starting ground term
	 * @param witness the exported witness
	 * @param rules the original input rules in their numbering order
	 * @param repetitions the repetition count for each block
	 * @return the final term
	 */
	private static Term pass(Term source, DerivationWitness witness, List<RuleTrs> rules, List<Integer> repetitions) {
		Term current = source;
		for (int block = 0; block < witness.loop().size(); block++)
			for (int count = 0; count < repetitions.get(block); count++)
				current = rewrite(current, rules.get(witness.loop().get(block).getFirst().ruleNumber() - 1));
		return current;
	}

	/**
	 * Applies one ordinary rewrite at a matching position.
	 *
	 * @param source the ground term
	 * @param original the selected original rule
	 * @return the successor term
	 */
	private static Term rewrite(Term source, RuleTrs original) {
		RuleTrs fresh = original.deepCopy();
		for (Position position : source) {
			Substitution match = new Substitution();
			if (fresh.getLeft().isMoreGeneralThan(source.get(position), match))
				return source.replace(position, fresh.getRight().apply(match));
		}
		throw new AssertionError("No rewrite with " + original + " in " + source);
	}

	/**
	 * Parses a pattern with shared residual variables and a proposed history.
	 *
	 * @param left the textual left side
	 * @param right the textual right side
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
	 * Extracts a witness using only original input identities.
	 *
	 * @param pattern the proved pattern
	 * @param rules the input rules
	 * @return the exported witness
	 */
	private static DerivationWitness witness(PatternRuleTrs pattern, List<RuleTrs> rules) {
		return new ArgumentIclp25(pattern).getWitness(trs(rules)).orElseThrow();
	}

	/**
	 * Formats a unary context power for an independent expected term.
	 *
	 * @param n the exponent
	 * @param base the textual base term
	 * @return s raised to n around the base
	 */
	private static String power(int n, String base) {
		return "s(".repeat(n) + base + ")".repeat(n);
	}

	/**
	 * Parses an ordinary rule in a fresh variable scope.
	 *
	 * @param text the rule text
	 * @return the rule
	 * @throws IOException if parsing fails
	 */
	private static RuleTrs rule(String text) throws IOException {
		return new ParserString().parseTrsRule(text, new HashMap<>());
	}

	/**
	 * Parses a ground term.
	 *
	 * @param text the term text
	 * @return the term
	 * @throws IOException if parsing fails
	 */
	private static Term term(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Wraps original rules in a TRS without copying their identities.
	 *
	 * @param rules the input rules
	 * @return the TRS
	 */
	private static Trs trs(List<RuleTrs> rules) {
		return new Trs("context-shift-witness", rules, "FULL");
	}
}
