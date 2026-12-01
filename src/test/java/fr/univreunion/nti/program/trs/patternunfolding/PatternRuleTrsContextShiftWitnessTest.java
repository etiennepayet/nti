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
 * Checks context-shift provenance, symbolic export and concrete rewrite passes.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsContextShiftWitnessTest {
	/**
	 * Replays both schemas with unequal context exponents under an outer context.
	 * Copies preserve source identities and the closing step returns to the root.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void replaysBothSchemasWithPowersAndCopiedRules() throws IOException {
		for (boolean ternary : List.of(false, true)) {
			RuleTrs closing = rule(ternary ? "box(p(0,A,A)) -> q(A)" : "box(p(0,A)) -> q(A)");
			RuleTrs shifting = rule(ternary ? "p(s(s(X)),Y,Z) -> p(X,s(s(s(Y))),Z)" :
					"p(s(s(X)),Y) -> p(X,s(s(s(Y))))");
			PatternRuleTrs pattern = shift(closing.deepCopy().deepCopy(), shifting.deepCopy());
			String before = pattern.toString();
			for (PatternRuleTrs copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
				assertSame(pattern.getProvenance(), copy.getProvenance());
				for (int n : List.of(0, 1, 3)) {
					PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(copy, trs(List.of(closing, shifting)), n,
							term("a")).orElseThrow();
					assertTrue(replay.target().deepEquals(term("q(" + power(3 * n, "a") + ")")));
					assertEquals(n + 1, replay.actions().size());
					assertEquals(new WitnessAction(1, "root"), replay.actions().getLast());
					assertTrue(replay.actions().subList(0, n).stream()
							.allMatch(action -> action.equals(new WitnessAction(2, "1"))));
					assertSame(closing, copy.getProvenance().stepsAt(n).orElseThrow().getLast().rule());
				}
			}
			assertEquals(before, pattern.toString());
			assertEquals(new WitnessAction(2, "root"), PatternRuleTrsReplay.at(pattern,
					trs(List.of(shifting, closing)), 2, term("a")).orElseThrow().actions().getLast());
		}
	}

	/**
	 * Exports actual forward compositions for both schemas at root and below a
	 * context, then checks several passes using only the exported input rules.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsBothSchemasAtRootAndUnderContext() throws IOException {
		for (boolean ternary : List.of(false, true))
			for (boolean wrapped : List.of(false, true)) {
				List<RuleTrs> rules = growthRules(ternary, wrapped);
				PatternRuleTrs pattern = growth(rules.stream().map(RuleTrs::deepCopy).toList());
				DerivationWitness witness = witness(pattern.deepCopy(), rules);
				assertEquals("h(s(0))", witness.start());
				assertEquals(List.of(List.of(new WitnessAction(1, "any")),
						List.of(new WitnessAction(3, "any")), List.of(new WitnessAction(2, "any"))), witness.loop());
				assertTrue(witness.stem().isEmpty());
				assertEquals("root", witness.loopPrefix());
				Term current = term(witness.start());
				for (int n = 1; n <= 8; n++) {
					current = pass(current, witness, rules, List.of(1, n, 1));
					assertTrue(current.deepEquals(term("h(" + power(n + 1, "0") + ")")));
				}
			}
	}

	/**
	 * Composes a complete macro below another context: shifting and closing
	 * positions are both prefixed, but retain their distinct relative positions.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void composesUnderAnotherContext() throws IOException {
		List<RuleTrs> core = growthRules(true, true);
		RuleTrs enclosing = rule("wrap(h(X)) -> wrap(h(X))");
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(enclosing);
		PatternRuleTrs pattern = entry.unfoldForwardsWith(growth(core), new Position(0),
				entry.getRight().get(new Position(0)), 2);
		assertNotNull(pattern);
		List<RuleTrs> rules = List.of(enclosing, core.getFirst(), core.get(1), core.get(2));
		PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(pattern, trs(rules), 2, term("0")).orElseThrow();
		assertEquals(List.of(new WitnessAction(1, "root"), new WitnessAction(2, "1"),
				new WitnessAction(4, "1.1"), new WitnessAction(4, "1.1"), new WitnessAction(3, "1")), replay.actions());
		DerivationWitness witness = witness(pattern, rules);
		assertTrue(pass(term(witness.start()), witness, rules, List.of(1, 1, 1, 1))
				.deepEquals(term("wrap(h(s(s(0))))")));
	}

	/**
	 * Checks shifted phases and fixed zero/positive counts, including omission
	 * of the zero-count first block so every pass begins positively.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void supportsShiftedAndFixedParameters() throws IOException {
		List<RuleTrs> rules = growthRules(false, true);
		PatternRuleTrs shifted = pattern("h(X){X->s(X)}{X->s(s(0))}",
				"h(X){X->s(X)}{X->s(s(s(0)))}", PatternRuleTrsProvenance.shifted(growth(rules).getProvenance(), 2));
		DerivationWitness witness = witness(shifted, rules);
		assertEquals("h(s(s(s(0))))", witness.start());
		assertTrue(pass(term(witness.start()), witness, rules, List.of(1, 3, 1))
				.deepEquals(term("h(s(s(s(s(0)))))")));

		List<RuleTrs> loop = List.of(rule("p(0,A) -> p(A,0)"), rule("p(s(X),Y) -> p(X,s(Y))"));
		PatternRuleTrs macro = shift(loop.getFirst(), loop.get(1));
		for (int n : List.of(0, 2)) {
			String side = "p(" + power(n, "0") + ",0){}{}";
			PatternRuleTrs fixed = pattern(side, side, PatternRuleTrsProvenance.fixed(macro.getProvenance(), n));
			DerivationWitness exported = witness(fixed, loop);
			List<Integer> repetitions = n == 0 ? List.of(1) : List.of(n, 1);
			assertEquals(n == 0 ? 1 : 2, exported.loop().size());
			assertTrue(pass(term(exported.start()), exported, loop, repetitions).deepEquals(term(exported.start())));
		}
	}

	/**
	 * Rejects an invented parameterized proof that agrees with its trace only
	 * at zero; finite agreement cannot establish the context-shift schema.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsFiniteAgreementWithForgedSymbolicEndpoints() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(0,A) -> p(0,A)"), rule("p(s(X),Y) -> p(X,s(Y))"));
		PatternRuleTrs forged = pattern("p(X,0){X->s(X)}{X->0}", "p(X,0){X->s(X)}{X->0}",
				shift(rules.getFirst(), rules.get(1)).getProvenance());
		assertTrue(forged.getSpecialRuleCertificate().isPresent());
		assertTrue(PatternRuleTrsReplay.at(forged, trs(rules), 0, term("0")).isPresent());
		assertTrue(new ArgumentIclp25(forged).getWitness(trs(rules)).isEmpty());
	}

	/**
	 * Refuses forged macro positions, swapped rule roles, foreign origins,
	 * excessive shifts and interrupted extraction without altering proof search.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsInvalidHistoriesAndKeepsBounds() throws IOException {
		List<RuleTrs> rules = growthRules(false, true);
		PatternRuleTrs valid = growth(rules);
		for (PatternRuleTrsProvenance history : List.of(
				PatternRuleTrsProvenance.contextShift(rules.get(2), rules.get(1), new Position()),
				PatternRuleTrsProvenance.contextShift(rules.get(1), rules.get(2), new Position(0)),
				PatternRuleTrsProvenance.contextShift(rules.get(2), rules.get(1), new Position(4)))) {
			PatternRuleTrs forged = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 1,
					PatternRuleTrsProvenance.unfold(PatternRuleTrsProvenance.original(rules.getFirst()), history, new Position()));
			assertTrue(new ArgumentIclp25(forged).getWitness(trs(rules)).isEmpty());
		}
		Trs foreign = trs(growthRules(false, true));
		assertThrows(IllegalArgumentException.class, () -> new ArgumentIclp25(valid).getWitness(foreign));
		assertTrue(valid.getProvenance().stepsAt(4_096).isEmpty());
		PatternRuleTrs oversized = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 1,
				PatternRuleTrsProvenance.shifted(valid.getProvenance(), Integer.MAX_VALUE));
		assertTrue(new ArgumentIclp25(oversized).getWitness(trs(rules)).isEmpty());
		Thread.currentThread().interrupt();
		try {
			assertTrue(new ArgumentIclp25(valid).getWitness(trs(rules)).isEmpty());
			assertTrue(Thread.currentThread().isInterrupted());
		} finally { assertTrue(Thread.interrupted()); }
	}

	/**
	 * Builds rules whose context-shift macro transfers a counter before growth.
	 *
	 * @param ternary whether the closure checks equality of two arguments
	 * @param wrapped whether the macro shifts below a surrounding box
	 * @return the entry, closing and shifting input rules
	 * @throws IOException if parsing fails
	 */
	private static List<RuleTrs> growthRules(boolean ternary, boolean wrapped) throws IOException {
		String start = ternary ? "p(X,0,X)" : "p(X,0)";
		String close = ternary ? "p(0,A,A)" : "p(0,A)";
		if (wrapped) {
			start = "box(" + start + ")";
			close = "box(" + close + ")";
		}
		return List.of(rule("h(X) -> " + start), rule(close + " -> h(s(A))"),
				rule(ternary ? "p(s(X),Y,Z) -> p(X,s(Y),Z)" : "p(s(X),Y) -> p(X,s(Y))"));
	}

	/**
	 * Unfolds the entry with the actual context-shift producer result.
	 *
	 * @param rules the entry, closing and shifting rules
	 * @return the special composed pattern
	 */
	private static PatternRuleTrs growth(List<RuleTrs> rules) {
		PatternRuleTrs entry = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rules.getFirst());
		PatternRuleTrs result = entry.unfoldForwardsWith(shift(rules.get(1), rules.get(2)),
				new Position(), entry.getRight(), 1);
		assertNotNull(result);
		assertTrue(result.getSpecialRuleCertificate().isPresent(), result::toString);
		return result;
	}

	/**
	 * Produces a context-shift pattern from the selected rules.
	 *
	 * @param closing the enclosing closing rule
	 * @param shifting the shifting rule
	 * @return the first produced pattern
	 */
	private static PatternRuleTrs shift(RuleTrs closing, RuleTrs shifting) {
		return CorrectPatternRuleTrsProducer.collectPatternRulesFromContextShift(closing, shifting).iterator().next();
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
