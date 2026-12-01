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

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.patternunfolding.patternproducer.CorrectPatternRuleTrsProducer;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks original-rule histories and finite replay independently of JSON export.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsProvenanceTest {
	/**
	 * Preserves rule identities across both copy APIs and residual grounding.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void trivialCopiesKeepOriginalIdentity() throws IOException {
		RuleTrs original = rule("f(X) -> g(X,X)");
		PatternRuleTrs pattern = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		for (PatternRuleTrs copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertSame(pattern.getProvenance(), copy.getProvenance());
			for (int n : List.of(0, 1, 4)) {
				PatternRuleTrsReplay replay = replay(copy, List.of(original), n);
				assertTrue(replay.source().deepEquals(term("f(0)")));
				assertTrue(replay.target().deepEquals(term("g(0,0)")));
				assertEquals(List.of(new WitnessAction(1, "root")), replay.actions());
			}
		}
	}

	/**
	 * Checks Proposition 9 at zero and positive indexes, including a second-child context.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void proposition9RetainsNestedPositionsAndNumbering() throws IOException {
		List<RuleTrs> rules = List.of(rule("f(s(X)) -> pair(k,f(X))"), rule("f(0) -> a"));
		String before = rules.toString();
		PatternRuleTrs pattern = prop9(rules);
		for (int n : List.of(0, 1, 3)) {
			PatternRuleTrsReplay replay = replay(pattern.deepCopy(), rules, n);
			assertTrue(replay.source().deepEquals(term("f(" + "s(".repeat(n) + "0" + ")".repeat(n) + ")")));
			assertTrue(replay.target().deepEquals(term("pair(k,".repeat(n) + "a" + ")".repeat(n))));
			assertEquals(n + 1, replay.actions().size());
			assertEquals(new WitnessAction(2, n == 0 ? "root" : "2.".repeat(n - 1) + "2"),
					replay.actions().getLast());
		}
		List<RuleTrs> reversed = new ArrayList<>(rules);
		Collections.reverse(reversed);
		assertEquals(new WitnessAction(1, "2.2"), replay(pattern, reversed, 2).actions().getLast());
		assertEquals(before, rules.toString());
		Trs foreign = trs(List.of(rule("f(s(X)) -> pair(k,f(X))"), rule("f(0) -> a")));
		Term zero = term("0");
		assertThrows(IllegalArgumentException.class, () -> PatternRuleTrsReplay.at(pattern, foreign, 2, zero));
	}

	/**
	 * Replays composition with a parameterized derivation below a non-root position.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void unfoldsParameterizedTraceBelowContext() throws IOException {
		RuleTrs entry = rule("h(X) -> box(f(X))");
		List<RuleTrs> pumping = List.of(rule("f(s(X)) -> g(f(X))"), rule("f(0) -> a"));
		List<RuleTrs> originals = List.of(entry, pumping.get(0), pumping.get(1));
		PatternRuleTrs source = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(entry);
		PatternRuleTrs result = source.unfoldForwardsWith(prop9(pumping), new Position(0),
				source.getRight().get(new Position(0)), 1);
		assertNotNull(result);
		for (int n : List.of(0, 1, 3)) {
			PatternRuleTrsReplay replay = replay(result.deepCopy(), originals, n);
			assertEquals(n + 2, replay.actions().size());
			assertEquals(new WitnessAction(1, "root"), replay.actions().getFirst());
			assertEquals(new WitnessAction(3, "1.".repeat(n) + "1"), replay.actions().getLast());
			assertTrue(replay.target().deepEquals(term("box(" + "g(".repeat(n) + "a" + ")".repeat(n) + ")")));
		}
	}

	/**
	 * Records finite instantiation as a fixed original parameter.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void finiteWeakeningFixesParameter() throws IOException {
		List<RuleTrs> rules = List.of(rule("gt(s(X),s(Y)) -> gt(X,Y)"), rule("gt(s(X),0) -> true"));
		PatternRuleTrs source = prop9(rules);
		SimplePatternTerm other = pattern("gt(X1,Y1){X1->s(X1)}{X1->s(0),Y1->0}");
		List<PatternRuleTrs> weakened = new ArrayList<>(source.weaken(source.getLeft(), other));
		assertEquals(2, weakened.size());
		for (int n : List.of(0, 1, 4))
			assertEquals(List.of(new WitnessAction(2, "root")), replay(weakened.get(1), rules, n).actions());
	}

	/**
	 * Records the offset of unary hat weakening and the doubled diagonal count
	 * of its two-parameter sibling.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void shiftedWeakeningRecordsOffset() throws IOException {
		List<RuleTrs> rules = List.of(rule("gt(s(X),0) -> gt(X,0)"), rule("gt(0,0) -> true"));
		PatternRuleTrs source = prop9(rules);
		SimplePatternTerm other = pattern("gt(X,Y){X->s(X),Y->s(Y)}{X->s(X),Y->0}");
		List<PatternRuleTrs> weakened = new ArrayList<>(source.weaken(source.getLeft(), other));
		assertEquals(3, weakened.size());
		for (int n : List.of(0, 1, 3))
			assertEquals(n + 2, replay(weakened.get(1), rules, n).actions().size());
		assertTrue(weakened.get(2).getProvenance().unavailableReason().isEmpty());
		for (int n : List.of(0, 1, 3))
			assertEquals(2 * n + 2, replay(weakened.get(2), rules, n).actions().size());
	}

	/**
	 * Checks affine composition order and deterministic split bounds.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesSplitShiftAndFixedIndicesInOrder() throws IOException {
		List<RuleTrs> rules = List.of(rule("gt(s(X),0) -> gt(X,0)"), rule("gt(0,0) -> true"));
		PatternRuleTrsProvenance history = prop9(rules).getProvenance();
		PatternRuleTrsProvenance splitAfterShift = PatternRuleTrsProvenance.split(
				PatternRuleTrsProvenance.shifted(history, 2), 3);
		PatternRuleTrsProvenance shiftAfterSplit = PatternRuleTrsProvenance.shifted(
				PatternRuleTrsProvenance.split(history, 3), 2);
		assertEquals(2, splitAfterShift.phases().orElseThrow().getFirst().multiplier());
		assertEquals(5, splitAfterShift.phases().orElseThrow().getFirst().offset());
		assertEquals(7, shiftAfterSplit.phases().orElseThrow().getFirst().offset());
		for (int n : List.of(0, 1, 3)) {
			assertEquals(2 * n + 6, splitAfterShift.stepsAt(n).orElseThrow().size());
			assertEquals(2 * n + 8, shiftAfterSplit.stepsAt(n).orElseThrow().size());
			assertEquals(8, PatternRuleTrsProvenance.fixed(PatternRuleTrsProvenance.split(history, 3), 2)
					.stepsAt(n).orElseThrow().size());
			assertEquals(3, PatternRuleTrsProvenance.split(PatternRuleTrsProvenance.fixed(history, 2), 3)
					.stepsAt(n).orElseThrow().size());
		}
		assertTrue(PatternRuleTrsProvenance.split(history, Integer.MAX_VALUE).phases().isEmpty());
		assertTrue(PatternRuleTrsProvenance.split(history, Integer.MAX_VALUE).stepsAt(1).isEmpty());
		assertThrows(IllegalArgumentException.class, () -> PatternRuleTrsProvenance.split(history, -1));
		PatternRuleTrsProvenance deep = history;
		for (int i = 0; i < 13; i++) deep = PatternRuleTrsProvenance.split(deep, 0);
		assertTrue(deep.phases().isEmpty());
	}

	/**
	 * Keeps missing origins explicitly unavailable after copies and unfolding.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void unsupportedOriginsRemainUnavailable() throws IOException {
		PatternRuleTrs unknown = PatternRuleTrs.tryBuild(pattern("f(X){}{}"), pattern("g(X){}{}"), 0);
		assertTrue(unknown.deepCopy().getProvenance().unavailableReason().isPresent());
		RuleTrs closing = rule("g(X) -> h(X)");
		PatternRuleTrs unfolded = unknown.unfoldForwardsWith(
				CorrectPatternRuleTrsProducer.buildTrivialPatternRule(closing), new Position(), unknown.getRight(), 1);
		assertNotNull(unfolded);
		assertTrue(unfolded.getProvenance().unavailableReason().isPresent());
		assertTrue(PatternRuleTrsReplay.at(unfolded, trs(List.of(closing)), 0, term("0")).isEmpty());
	}

	/**
	 * Rejects a wrong trace or endpoint, oversized requests and interrupted replay.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void replayChecksRatherThanTrustingProvenance() throws IOException {
		RuleTrs original = rule("f(0) -> a");
		PatternRuleTrs wrongTarget = PatternRuleTrs.tryBuild(pattern("f(0){}{}"), pattern("b{}{}"), 0,
				PatternRuleTrsProvenance.original(original));
		Trs trs = trs(List.of(original));
		Term zero = term("0");
		assertTrue(PatternRuleTrsReplay.at(wrongTarget, trs, 0, zero).isEmpty());
		PatternRuleTrs wrongSource = PatternRuleTrs.tryBuild(pattern("g(0){}{}"), pattern("a{}{}"), 0,
				PatternRuleTrsProvenance.original(original));
		assertTrue(PatternRuleTrsReplay.at(wrongSource, trs, 0, zero).isEmpty());
		assertTrue(PatternRuleTrsReplay.at(wrongSource, trs, 65, zero).isEmpty());
		assertThrows(IllegalArgumentException.class, () -> PatternRuleTrsReplay.at(wrongSource, trs, -1, zero));
		assertTrue(PatternRuleTrsProvenance.proposition9(original, original, new Position()).stepsAt(4_096).isEmpty());
		Thread.currentThread().interrupt();
		try {
			assertTrue(PatternRuleTrsReplay.at(wrongSource, trs, 0, zero).isEmpty());
			assertTrue(Thread.currentThread().isInterrupted());
		} finally {
			assertTrue(Thread.interrupted());
		}
	}

	/**
	 * Replays one finite instance.
	 *
	 * @param pattern the pattern rule
	 * @param rules the original input
	 * @param index the parameter value
	 * @return the checked derivation
	 * @throws IOException if grounding parsing fails
	 */
	private static PatternRuleTrsReplay replay(PatternRuleTrs pattern, List<RuleTrs> rules, int index) throws IOException {
		return PatternRuleTrsReplay.at(pattern, trs(rules), index, term("0")).orElseThrow();
	}

	/**
	 * Produces the first Proposition 9 pattern.
	 *
	 * @param rules the pumping and closing rules
	 * @return the generated pattern
	 */
	private static PatternRuleTrs prop9(List<RuleTrs> rules) {
		return CorrectPatternRuleTrsProducer.collectPatternRulesWithProp9Wst25(rules.get(0), rules.get(1)).iterator().next();
	}

	/**
	 * Parses a rule with a fresh variable scope.
	 *
	 * @param text the rule text
	 * @return the parsed rule
	 * @throws IOException if parsing fails
	 */
	private static RuleTrs rule(String text) throws IOException {
		return new ParserString().parseTrsRule(text, new HashMap<>());
	}

	/**
	 * Parses a simple pattern with a fresh variable scope.
	 *
	 * @param text the pattern text
	 * @return the parsed pattern
	 * @throws IOException if parsing fails
	 */
	private static SimplePatternTerm pattern(String text) throws IOException {
		return new ParserString().parseSimplePatternTerm(text, new HashMap<>());
	}

	/**
	 * Parses a ground term.
	 *
	 * @param text the term text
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
	 * @return the TRS
	 */
	private static Trs trs(List<RuleTrs> rules) {
		return new Trs("pattern-replay", rules, "FULL");
	}
}
