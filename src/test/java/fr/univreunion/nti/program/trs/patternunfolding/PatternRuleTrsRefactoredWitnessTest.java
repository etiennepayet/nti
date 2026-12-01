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
import fr.univreunion.nti.program.pattern.RefactoredPatternRule;
import fr.univreunion.nti.program.pattern.SpecialRuleCertificate;
import fr.univreunion.nti.program.pattern.SpecialRuleCoefficients;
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
 * Checks equivalence, variable sharing and witness export after refactoring.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternRuleTrsRefactoredWitnessTest {
	/**
	 * Exports a refactored trivial rule and preserves its certificate on copies.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsContextGrowthAndCopiesItsRefactoring() throws IOException {
		RuleTrs original = rule("p(X) -> p(s(X))");
		PatternRuleTrs pattern = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		assertTrue(pattern.getDirectSpecialRuleCoefficients().isEmpty());
		RefactoredPatternRule transformed = certificate(pattern).refactoring();
		assertNotNull(transformed);
		Map<Term, Term> copies = new HashMap<>();
		for (PatternRuleTrs copy : List.of(pattern.deepCopy(), pattern.deepCopy(copies))) {
			RefactoredPatternRule refactoring = certificate(copy).refactoring();
			assertNotSame(transformed.left(), refactoring.left());
			assertNotSame(transformed.right(), refactoring.right());
			assertEquals(copy.getLeft().getUpsilon().getVariables(), refactoring.left().getUpsilon().getVariables());
			assertEquals(copy.getRight().getUpsilon().getVariables(), refactoring.right().getUpsilon().getVariables());
			assertNotSame(pattern.getLeft().getUpsilon().get(0), copy.getLeft().getUpsilon().get(0));
			DerivationWitness witness = witness(copy, List.of(original));
			assertEquals("p(0)", witness.start());
			assertEquals(List.of(List.of(new WitnessAction(1, "any"))), witness.loop());
			Term current = term(witness.start());
			for (int i = 1; i <= 10; i++) {
				current = pass(current, witness, List.of(original));
				assertTrue(current.deepEquals(term("p(" + "s(".repeat(i) + "0" + ")".repeat(i) + ")")));
			}
		}
		assertNotNull(copies.get(original.getLeft().get(0)));
		assertNotSame(original.getLeft().get(0), copies.get(original.getLeft().get(0)));
		assertEquals("p(0)", witness(pattern, List.of(original)).start());
	}

	/**
	 * Checks a composed original-rule derivation and input-order numbering after refactoring.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsComposedRefactoredProof() throws IOException {
		RuleTrs first = rule("p(X) -> q(X)");
		RuleTrs second = rule("q(Y) -> p(s(Y))");
		Map<String, Variable> variables = new HashMap<>();
		variables.put("X", (Variable) first.getLeft().get(0));
		PatternRuleTrs unfolded = PatternRuleTrs.tryBuild(SimplePatternTerm.of(first.getLeft()),
				SimplePatternTerm.of(new ParserString().parseTerm("p(s(X))", variables)), 1,
				PatternRuleTrsProvenance.unfold(PatternRuleTrsProvenance.original(first),
						PatternRuleTrsProvenance.original(second), new Position()));
		assertNotNull(certificate(unfolded).refactoring());
		List<RuleTrs> reversed = List.of(second, first);
		DerivationWitness witness = witness(unfolded, reversed);
		assertEquals(List.of(List.of(new WitnessAction(2, "any")),
				List.of(new WitnessAction(1, "any"))), witness.loop());
		assertTrue(pass(term(witness.start()), witness, reversed).deepEquals(term("p(s(0))")));
	}

	/**
	 * Checks refactoring alongside a growing parameter and residual variable.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void retainsParameterizedInstancesAndResidualVariableGrowth() throws IOException {
		RuleTrs original = rule("p(X,Y) -> p(s(X),t(Y))");
		Map<String, Variable> variables = new HashMap<>();
		PatternRuleTrs pattern = PatternRuleTrs.tryBuild(
				pattern("p(A,Y){A->s(A)}{A->0}", variables),
				pattern("p(A,t(Y)){A->s(A)}{A->s(0)}", variables), 0,
				PatternRuleTrsProvenance.original(original));
		assertNotNull(certificate(pattern).refactoring());
		assertEquals(1, certificate(pattern).coefficients().k());
		DerivationWitness witness = witness(pattern, List.of(original));
		assertEquals("p(s(0),0)", witness.start());
		Term current = term(witness.start());
		for (int i = 1; i <= 5; i++) {
			current = pass(current, witness, List.of(original));
			assertTrue(current.deepEquals(term("p(" + "s(".repeat(i + 1) + "0" + ")".repeat(i + 1) +
					"," + "t(".repeat(i) + "0" + ")".repeat(i) + ")")));
		}
	}

	/**
	 * Independent variants of the sides must not erase residual variable sharing.
	 * Grounding every variable to zero would conceal this incorrect refactoring.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsIndependentRenamingOfOneRefactoredSide() throws IOException {
		RuleTrs original = rule("p(X) -> p(s(X))");
		PatternRuleTrs pattern = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		RefactoredPatternRule refactoring = certificate(pattern).refactoring();
		SimplePatternTerm independentlyRenamed = refactoring.right().deepCopy();
		assertTrue(refactoring.right().getUpsilon().isVariantOf(independentlyRenamed.getUpsilon()));
		PatternRuleTrs forged = withCertificate(pattern, new SpecialRuleCertificate(certificate(pattern).coefficients(),
				new RefactoredPatternRule(refactoring.left(), independentlyRenamed)));
		Trs trs = trs(List.of(original));
		assertTrue(PatternRuleTrsReplay.at(forged, trs, 1, term("0")).isPresent());
		assertTrue(new ArgumentIclp25(forged).getWitness(trs).isEmpty());
		assertTrue(new ArgumentIclp25(forged.deepCopy()).getWitness(trs).isEmpty());
	}

	/**
	 * Rejects a transformation which agrees only at n=0, and incorrect coefficients.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsFiniteAgreementAndAlteredCoefficients() throws IOException {
		RuleTrs original = rule("p(X) -> p(s(X))");
		PatternRuleTrs valid = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		Map<String, Variable> variables = new HashMap<>();
		variables.put("X", (Variable) original.getLeft().get(0));
		RefactoredPatternRule wrong = new RefactoredPatternRule(
				pattern("p(A){A->s(A)}{A->X}", variables),
				pattern("p(A){A->s(A)}{A->s(X)}", variables));
		assertTrue(wrong.left().instantiateAt(0).deepEquals(valid.getLeft().instantiateAt(0)));
		assertTrue(wrong.right().instantiateAt(0).deepEquals(valid.getRight().instantiateAt(0)));
		SpecialRuleCertificate wrongCertificate = new SpecialRuleCertificate(
				new SpecialRuleCoefficients(1, 1, -1, -1, 0, 1, 0), wrong);
		Trs trs = trs(List.of(original));
		assertTrue(new ArgumentIclp25(withCertificate(valid, wrongCertificate)).getWitness(trs).isEmpty());
		SpecialRuleCertificate altered = new SpecialRuleCertificate(
				new SpecialRuleCoefficients(0, 0, -1, -1, 0, 2, 0), certificate(valid).refactoring());
		assertTrue(new ArgumentIclp25(withCertificate(valid, altered)).getWitness(trs).isEmpty());
	}

	/**
	 * Preserves missing provenance, original identities, and interruption behavior.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesRefusalsForUnsupportedHistoriesAndInterruption() throws IOException {
		RuleTrs original = rule("p(X) -> p(s(X))");
		PatternRuleTrs valid = CorrectPatternRuleTrsProducer.buildTrivialPatternRule(original);
		PatternRuleTrs unknown = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 0);
		Trs trs = trs(List.of(original));
		assertTrue(new ArgumentIclp25(unknown.deepCopy()).getWitness(trs).isEmpty());
		RuleTrs unrelated = rule("p(X) -> q(X)");
		PatternRuleTrs wrongHistory = PatternRuleTrs.tryBuild(valid.getLeft(), valid.getRight(), 0,
				PatternRuleTrsProvenance.original(unrelated));
		assertTrue(new ArgumentIclp25(wrongHistory).getWitness(trs(List.of(unrelated))).isEmpty());
		Trs foreign = trs(List.of(rule("p(X) -> p(s(X))")));
		assertThrows(IllegalArgumentException.class, () -> new ArgumentIclp25(valid).getWitness(foreign));
		Thread.currentThread().interrupt();
		try {
			assertTrue(new ArgumentIclp25(valid).getWitness(trs).isEmpty());
		} finally { assertTrue(Thread.interrupted()); }
	}

	/**
	 * A direct unary linear-system proof exports without a special-rule certificate.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exportsDirectUnaryLinearSystemProofs() throws IOException {
		RuleTrs original = rule("p(X,Y) -> p(s(X),s(s(Y)))");
		Map<String, Variable> variables = new HashMap<>();
		PatternRuleTrs linear = PatternRuleTrs.tryBuild(
				pattern("p(A,B){A->s(A),B->s(s(B))}{A->0,B->0}", variables),
				pattern("p(A,B){A->s(A),B->s(s(B))}{A->s(0),B->s(s(0))}", variables), 0,
				PatternRuleTrsProvenance.original(original));
		assertEquals(1, linear.getLeft().getArity());
		assertNotNull(linear.getNonTerminatingTerm());
		assertTrue(linear.getSpecialRuleCertificate().isEmpty());
		Trs trs = trs(List.of(original));
		assertTrue(PatternRuleTrsReplay.at(linear, trs, 1, term("0")).isPresent());
		DerivationWitness exported = new ArgumentIclp25(linear).getWitness(trs).orElseThrow();
		Term current = term(exported.start());
		for (int n = 1; n <= 4; n++) {
			PatternRuleTrsReplay replay = PatternRuleTrsReplay.at(linear, trs, n, term("0")).orElseThrow();
			assertTrue(current.deepEquals(replay.source()));
			current = pass(current, exported, List.of(original));
		}
	}

	/**
	 * Copies the shared analysis for LP rules too, without enabling LP export.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void copiesLpRefactoringWithoutEnablingItsExport() throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		ParserString parser = new ParserString();
		PatternRuleLp original = PatternRuleLp.tryBuild(
				SimplePatternTerm.of(parser.parseTerm("p(X)", variables)),
				SimplePatternTerm.of(parser.parseTerm("p(s(X))", variables)), 0);
		assertNotNull(original.getSpecialRuleCertificate().orElseThrow().refactoring());
		PatternRuleLp copy = original.deepCopy();
		RefactoredPatternRule refactoring = copy.getSpecialRuleCertificate().orElseThrow().refactoring();
		assertEquals(copy.getLeft().getUpsilon().getVariables(), refactoring.left().getUpsilon().getVariables());
		assertNotSame(original.getSpecialRuleCertificate().orElseThrow().refactoring().left(), refactoring.left());
		assertTrue(new ArgumentIclp25(copy).getWitness(trs(List.of(rule("p(X) -> p(s(X))")))).isEmpty());
	}

	/**
	 * Builds an intentionally unchecked analysis candidate for rejection tests.
	 *
	 * @param pattern the original pattern and provenance
	 * @param certificate the proposed special-rule data
	 * @return the pattern carrying those data
	 */
	private static PatternRuleTrs withCertificate(PatternRuleTrs pattern, SpecialRuleCertificate certificate) {
		return new PatternRuleTrs(pattern.getLeft(), pattern.getRight(), pattern.getIteration(),
				pattern.getNonTerminatingTerm(), pattern.getAlpha(), pattern.getProvenance(), certificate);
	}

	/**
	 * Retrieves retained special-rule data.
	 *
	 * @param pattern the analyzed pattern
	 * @return its certificate
	 */
	private static SpecialRuleCertificate certificate(PatternRuleTrs pattern) {
		return pattern.getSpecialRuleCertificate().orElseThrow();
	}

	/**
	 * Replays one pass, executing each singleton block once at the root.
	 *
	 * @param source the current ground term
	 * @param witness the exported witness
	 * @param rules the original rules in input order
	 * @return the reached term
	 */
	private static Term pass(Term source, DerivationWitness witness, List<RuleTrs> rules) {
		Term current = source;
		for (List<WitnessAction> block : witness.loop()) {
			assertEquals(1, block.size());
			assertEquals("any", block.getFirst().position());
			RuleTrs fresh = rules.get(block.getFirst().ruleNumber() - 1).deepCopy();
			Substitution match = new Substitution();
			assertTrue(fresh.getLeft().isMoreGeneralThan(current, match));
			current = fresh.getRight().apply(match);
		}
		return current;
	}

	/**
	 * Extracts a supported witness.
	 *
	 * @param pattern the analyzed pattern
	 * @param rules the original rules
	 * @return the exported witness
	 */
	private static DerivationWitness witness(PatternRuleTrs pattern, List<RuleTrs> rules) {
		return new ArgumentIclp25(pattern).getWitness(trs(rules)).orElseThrow();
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
	 * Parses a simple pattern in a shared variable scope.
	 *
	 * @param text the textual pattern
	 * @param variables the shared variable scope
	 * @return the parsed pattern
	 * @throws IOException if parsing fails
	 */
	private static SimplePatternTerm pattern(String text, Map<String, Variable> variables) throws IOException {
		return new ParserString().parseSimplePatternTerm(text, variables);
	}

	/**
	 * Wraps original rule identities in a TRS.
	 *
	 * @param rules the input rules
	 * @return the input TRS
	 */
	private static Trs trs(List<RuleTrs> rules) {
		return new Trs("refactored-pattern", rules, "FULL");
	}
}
