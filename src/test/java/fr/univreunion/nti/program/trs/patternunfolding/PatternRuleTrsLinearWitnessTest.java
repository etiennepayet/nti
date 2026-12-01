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
import fr.univreunion.nti.program.lp.patternunfolding.PatternRuleLp;
import fr.univreunion.nti.program.pattern.UnaryLinearCertificate;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.argument.ArgumentIclp25;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.program.witness.WitnessJson;
import fr.univreunion.nti.term.HatFunction;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.HatFunctionSymbol;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks affine continuation and symbolic provenance for unary linear witnesses.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsLinearWitnessTest {
	/**
	 * Preserves affine metadata and numbering across both copy APIs.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void copiesAffineCertificateAndExportsJson() throws IOException {
		RuleTrs rule = rule("p(X,Y) -> p(s(X),s(s(Y)))");
		PatternRuleTrs pattern = pattern(1, 1, PatternRuleTrsProvenance.original(rule.deepCopy()));
		UnaryLinearCertificate certificate = new UnaryLinearCertificate(1, 1);
		assertEquals(certificate, pattern.getNonTerminationCertificate().orElseThrow());
		for (PatternRuleTrs copy : List.of(pattern, pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertEquals(certificate, copy.getNonTerminationCertificate().orElseThrow());
			DerivationWitness witness = witness(copy, List.of(rule));
			assertEquals("p(s(0),s(s(0)))", witness.start());
			assertEquals(List.of(List.of(new WitnessAction(1, "any"))), witness.loop());
			assertTrue(WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad").contains("(r1,any)"));
		}
		PatternRuleLp lp = PatternRuleLp.tryBuild(pattern.getLeft(), pattern.getRight(), 0);
		for (PatternRuleLp copy : List.of(lp.deepCopy(), lp.deepCopy(new HashMap<>()))) {
			assertEquals(certificate, copy.getNonTerminationCertificate().orElseThrow());
			assertTrue(new ArgumentIclp25(copy).getWitness(trs(List.of(rule))).isEmpty());
		}
	}

	/**
	 * Checks multiplicative continuations and refuses nonground or incompatible
	 * endpoints even when the proposed coefficients are natural.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void validatesAffineConstraintsFromOriginalSides() throws IOException {
		PatternRuleTrs pattern = pattern(2, 3, PatternRuleTrsProvenance.unavailable("constraint test"));
		UnaryLinearCertificate certificate = new UnaryLinearCertificate(2, 3);
		assertEquals(certificate, pattern.getNonTerminationCertificate().orElseThrow());
		assertTrue(certificate.validates(pattern.getLeft(), pattern.getRight()));
		assertFalse(new UnaryLinearCertificate(2, 2).validates(pattern.getLeft(), pattern.getRight()));
		assertTrue(PatternRuleTrsWitness.extract(pattern, trs(List.of())).isEmpty());
		ParserString parser = new ParserString();
		SimplePatternTerm nonground = parser.parseSimplePatternTerm(
				"p(A,B){A->s(A),B->s(s(B))}{A->U,B->U}", new HashMap<>());
		assertFalse(new UnaryLinearCertificate(1, 0).validates(nonground, nonground));
		SimplePatternTerm differentContext = parser.parseSimplePatternTerm(
				"p(A,B){A->t(A),B->t(t(B))}{A->0,B->0}", new HashMap<>());
		assertFalse(certificate.validates(pattern.getLeft(), differentContext));
		SimplePatternTerm differentBase = parser.parseSimplePatternTerm(
				"q(A,B){A->s(A),B->s(s(B))}{A->0,B->0}", new HashMap<>());
		assertFalse(certificate.validates(pattern.getLeft(), differentBase));
		assertFalse(certificate.validates(pattern.getLeft(), null));
	}

	/**
	 * A constant-zero map uses its fixed point and removes both pumping blocks.
	 * Symbolic replay still verifies the derivation for every parameter.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsZeroFixedPointAfterDoubleShift() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(s(X),Y) -> p(X,Y)"),
				rule("p(X,s(s(Y))) -> p(X,Y)"), rule("p(0,0) -> p(0,0)"));
		PatternRuleTrs pattern = pattern(0, 0,
				PatternRuleTrsProvenance.twoContextShifts(rules.getFirst(), rules.get(1), rules.getLast()));
		assertEquals(new UnaryLinearCertificate(0, 0), pattern.getNonTerminationCertificate().orElseThrow());
		DerivationWitness witness = witness(pattern, rules);
		assertEquals("p(0,0)", witness.start());
		assertEquals(List.of(List.of(new WitnessAction(3, "any"))), witness.loop());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		for (int n : new int[] {0, 1, 3}) {
			PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(pattern, trs(rules), n, term("0")).orElseThrow();
			assertEquals(2 * n + 1, replay.actions().size());
		}
	}

	/**
	 * Retains positive phase offsets even when the affine parameter stays zero.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void retainsPositiveOffsetsAtZeroFixedPoint() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(s(X),Y) -> p(X,Y)"),
				rule("p(X,s(s(Y))) -> p(X,Y)"), rule("p(0,0) -> p(s(0),s(s(0)))"));
		PatternRuleTrsProvenance provenance = PatternRuleTrsProvenance.shifted(
				PatternRuleTrsProvenance.twoContextShifts(rules.getFirst(), rules.get(1), rules.getLast()), 1);
		PatternRuleTrs pattern = patternWithLeftOffset(1, 0, 1, provenance);
		assertEquals(new UnaryLinearCertificate(0, 0), pattern.getNonTerminationCertificate().orElseThrow());
		DerivationWitness witness = witness(pattern, rules);
		assertEquals("p(s(0),s(s(0)))", witness.start());
		assertEquals(List.of(List.of(new WitnessAction(1, "any")),
				List.of(new WitnessAction(2, "any")), List.of(new WitnessAction(3, "any"))), witness.loop());
		PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(pattern, trs(rules), 0, term("0")).orElseThrow();
		assertEquals(3, replay.actions().size());
		assertTrue(replay.source().deepEquals(replay.target()));
	}

	/**
	 * Constant-positive continuations retain pumping blocks and start positively.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsPositiveConstantContinuation() throws IOException {
		List<RuleTrs> rules = List.of(rule("p(s(X),Y) -> p(X,Y)"),
				rule("p(X,s(s(Y))) -> p(X,Y)"), rule("p(0,0) -> p(s(s(0)),s(s(s(s(0)))))"));
		PatternRuleTrs pattern = pattern(0, 2,
				PatternRuleTrsProvenance.twoContextShifts(rules.getFirst(), rules.get(1), rules.getLast()));
		assertEquals(new UnaryLinearCertificate(0, 2), pattern.getNonTerminationCertificate().orElseThrow());
		DerivationWitness witness = witness(pattern, rules);
		assertEquals("p(s(0),s(s(0)))", witness.start());
		assertEquals(3, witness.loop().size());
		PatternRuleTrsReplay first = PatternRuleTrsReplay.at(pattern, trs(rules), 1, term("0")).orElseThrow();
		PatternRuleTrsReplay next = PatternRuleTrsReplay.at(pattern, trs(rules), 2, term("0")).orElseThrow();
		assertTrue(first.source().deepEquals(term(witness.start())));
		assertTrue(first.target().deepEquals(next.source()));
		assertTrue(next.target().deepEquals(next.source()));
	}

	/**
	 * Rejects forged coefficients and a history that only agrees at parameter zero.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rechecksCertificateAndUniversalHistory() throws IOException {
		RuleTrs grow = rule("p(X,Y) -> p(s(X),s(s(Y)))");
		PatternRuleTrs valid = pattern(1, 1, PatternRuleTrsProvenance.original(grow));
		PatternRuleTrs forged = new PatternRuleTrs(valid.getLeft(), valid.getRight(), 0,
				valid.getNonTerminatingTerm(), valid.getAlpha(), valid.getProvenance(), new UnaryLinearCertificate(2, 1));
		assertTrue(PatternRuleTrsWitness.extract(forged, trs(List.of(grow))).isEmpty());
		RuleTrs ground = rule("p(0,0) -> p(0,0)");
		PatternRuleTrs finiteOnly = pattern(0, 0, PatternRuleTrsProvenance.original(ground));
		assertTrue(PatternRuleTrsReplay.at(finiteOnly, trs(List.of(ground)), 0, term("0")).isPresent());
		assertTrue(PatternRuleTrsWitness.extract(finiteOnly, trs(List.of(ground))).isEmpty());
		assertThrows(IllegalArgumentException.class,
				() -> PatternRuleTrsWitness.extract(valid, trs(List.of(grow.deepCopy()))));
		Thread.currentThread().interrupt();
		try { assertTrue(PatternRuleTrsWitness.extract(valid, trs(List.of(grow))).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
	}

	/**
	 * Builds p(s^n(0),s^(2n)(0)) to p(s^(a*n+b)(0),s^(2a*n+2b)(0)).
	 * Explicit hat functions retain contexts even when their coefficients vanish.
	 *
	 * @param multiplier the next parameter's multiplier
	 * @param offset the next parameter's offset
	 * @param provenance the proposed derivation
	 * @return the analyzed pattern
	 * @throws IOException if parsing fails
	 */
	private static PatternRuleTrs pattern(int multiplier, int offset, PatternRuleTrsProvenance provenance)
			throws IOException {
		return patternWithLeftOffset(0, multiplier, offset, provenance);
	}

	/**
	 * Builds counters with an additional constant on the left side.
	 *
	 * @param leftOffset the left parameter offset
	 * @param multiplier the right parameter coefficient
	 * @param offset the right parameter offset
	 * @param provenance the proposed derivation
	 * @return the analyzed pattern
	 * @throws IOException if parsing fails
	 */
	private static PatternRuleTrs patternWithLeftOffset(int leftOffset, int multiplier, int offset,
			PatternRuleTrsProvenance provenance) throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		ParserString parser = new ParserString();
		Term base = parser.parseTerm("p(A,B)", variables);
		Term context = parser.parseTerm("s(H)", variables);
		HatFunctionSymbol symbol = HatFunctionSymbol.intern(context, variables.get("H"));
		SimplePatternTerm left = side(base, variables, symbol, 1, leftOffset);
		SimplePatternTerm right = side(base, variables, symbol, multiplier, offset);
		return PatternRuleTrs.tryBuild(left, right, 0, provenance);
	}

	/**
	 * Builds the two ground counters with different coefficients.
	 *
	 * @param base the shared base term
	 * @param variables its variables
	 * @param symbol the successor context
	 * @param multiplier the parameter coefficient
	 * @param offset the constant coefficient
	 * @return the counter pattern
	 * @throws IOException if parsing fails
	 */
	private static SimplePatternTerm side(Term base, Map<String, Variable> variables,
			HatFunctionSymbol symbol, int multiplier, int offset) throws IOException {
		Substitution substitution = new Substitution();
		substitution.addReplace(variables.get("A"), new HatFunction(symbol, term("0"), List.of(multiplier, offset)));
		substitution.addReplace(variables.get("B"), new HatFunction(symbol, term("0"), List.of(2 * multiplier, 2 * offset)));
		return SimplePatternTerm.tryBuild(base, SimplePatternSubstitution.tryBuild(substitution));
	}

	/**
	 * Extracts a witness from the supplied original rules.
	 *
	 * @param pattern the analyzed pattern
	 * @param rules the original rules
	 * @return the witness
	 */
	private static DerivationWitness witness(PatternRuleTrs pattern, List<RuleTrs> rules) {
		return PatternRuleTrsWitness.extract(pattern, trs(rules)).orElseThrow();
	}

	/**
	 * Wraps the original rules.
	 *
	 * @param rules the original rules
	 * @return the input TRS
	 */
	private static Trs trs(List<RuleTrs> rules) { return new Trs("linear-pattern", rules, "FULL"); }

	/**
	 * Parses a rule with fresh variables.
	 *
	 * @param text the rule text
	 * @return the parsed rule
	 * @throws IOException if parsing fails
	 */
	private static RuleTrs rule(String text) throws IOException {
		return new ParserString().parseTrsRule(text, new HashMap<>());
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
}
