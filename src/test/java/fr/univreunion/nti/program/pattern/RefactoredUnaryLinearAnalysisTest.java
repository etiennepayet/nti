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

package fr.univreunion.nti.program.pattern;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.HashMap;
import java.util.Map;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks the boundary between contextual refactoring and ground linear proofs.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class RefactoredUnaryLinearAnalysisTest {
	/**
	 * Residual growth can be special after refactoring, but is not ground linear.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void residualGrowthRemainsOutsideTheGroundLinearCriterion() throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		SimplePatternTerm left = pattern("p(A,Z){A->s(A)}{A->0}", variables);
		SimplePatternTerm right = pattern("p(A,t(Z)){A->s(A)}{A->s(0)}", variables);
		RefactoredPatternRule refactoring = PatternRuleRefactorer.tryRefactor(left, right);
		assertNotNull(refactoring);
		assertNull(system(refactoring));
		PatternNonTerminationAnalysis analysis = PatternNonTerminationAnalyzer.analyze(left, right);
		assertNotNull(analysis.nonTerminatingTerm());
		SpecialRuleCertificate certificate = analysis.specialRuleCertificate();
		assertNotNull(certificate);
		assertNotNull(certificate.refactoring());
	}

	/**
	 * Unequal ground counters do not make a remaining residual variable ground.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void unequalCountersAndResidualGrowthAreNotAlreadyRecognized() throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		SimplePatternTerm left = pattern("p(A,B,Z){A->s(A),B->s(s(B))}{A->0,B->0}", variables);
		SimplePatternTerm right = pattern("p(A,B,t(Z)){A->s(A),B->s(s(B))}{A->s(0),B->s(s(0))}", variables);
		RefactoredPatternRule refactoring = PatternRuleRefactorer.tryRefactor(left, right);
		assertNotNull(refactoring);
		assertNull(system(refactoring));
		PatternNonTerminationAnalysis analysis = PatternNonTerminationAnalyzer.analyze(left, right);
		assertNull(analysis.nonTerminatingTerm());
		assertNull(analysis.certificate());
	}

	/**
	 * Grounding a growing unpumped argument introduces an impossible equation.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void groundContextGrowthCreatesAnInconsistentZeroRow() throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		SimplePatternTerm left = pattern("p(A,B,Z){A->s(A),B->s(s(B))}{A->0,B->0,Z->0}", variables);
		SimplePatternTerm right = pattern("p(A,B,t(Z)){A->s(A),B->s(s(B))}{A->s(0),B->s(s(0)),Z->0}", variables);
		RefactoredPatternRule refactoring = PatternRuleRefactorer.tryRefactor(left, right);
		assertNotNull(refactoring);
		LinearSystem linear = system(refactoring);
		assertNotNull(linear);
		assertFalse(linear.solve());
		assertNull(linear.findUnaryCertificate());
		PatternNonTerminationAnalysis analysis = PatternNonTerminationAnalyzer.analyze(left, right);
		assertNull(analysis.nonTerminatingTerm());
		assertNull(analysis.certificate());
	}

	/**
	 * Builds the same direct constraints used by the analysis on transformed sides.
	 *
	 * @param refactoring the transformed pattern sides
	 * @return their ground linear system, or null when incompatible
	 */
	private static LinearSystem system(RefactoredPatternRule refactoring) {
		Substitution renaming = new Substitution();
		assertTrue(refactoring.left().getBaseTerm().isVariantOf(refactoring.right().getBaseTerm(), renaming));
		return PatternLinearSystemBuilder.tryBuild(
				refactoring.left().getPatternSubstitution().getHatFunctionSubstitution().renameWith(renaming),
				refactoring.right().getPatternSubstitution().getHatFunctionSubstitution());
	}

	/**
	 * Parses a pattern in a shared variable scope.
	 *
	 * @param text the textual pattern
	 * @param variables the shared variable scope
	 * @return the parsed pattern
	 * @throws IOException if parsing fails
	 */
	private static SimplePatternTerm pattern(String text, Map<String, Variable> variables) throws IOException {
		return new ParserString().parseSimplePatternTerm(text, variables);
	}
}
