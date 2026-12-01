/*
 * Copyright 2025 Etienne Payet <etienne.payet at univ-reunion.fr>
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

import java.util.LinkedList;

import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Analyzes pattern rules for a ground nonterminating term.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */

final class PatternNonTerminationAnalyzer {

	/**
	 * Attempts to produce a ground nonterminating term and compute its
	 * <code>alpha</code> threshold.
	 *
	 * @param left the left-hand side of the rule
	 * @param right the right-hand side of the rule
	 * @return the analysis result
	 */
	static PatternNonTerminationAnalysis analyze(
			SimplePatternTerm left, SimplePatternTerm right) {

		if (right == null) return PatternNonTerminationAnalysis.failure();

		Threshold threshold = computeAlphaWithRefactoring(left, right);
		int alpha = threshold.alpha();
		if (alpha < 0) return PatternNonTerminationAnalysis.failure();

		return new PatternNonTerminationAnalysis(
				buildGroundWitness(left, alpha), alpha, threshold.certificate());
	}

	/**
	 * Builds a ground nontermination witness from the original left-hand side.
	 *
	 * @param originalLeft the original left-hand side
	 * @param alpha the computed alpha threshold
	 * @return the ground witness
	 */
	private static Function buildGroundWitness(
			SimplePatternTerm originalLeft, int alpha) {

		Term instantiatedLeft = originalLeft.instantiateAt(alpha);
		Function constant = new Function(
				FunctionSymbol.intern("0", 0),
				new LinkedList<>());
		return (Function) instantiatedLeft.replaceVariables(constant);
	}

	/**
	 * Computes alpha directly, then from refactored sides upon failure.
	 *
	 * @param left the original left-hand side
	 * @param right the original right-hand side
	 * @return the threshold and retained certificate, with a negative threshold upon failure
	 */
	private static Threshold computeAlphaWithRefactoring(
			SimplePatternTerm left, SimplePatternTerm right) {

		Threshold direct = computeAlpha(left, right);
		if (0 <= direct.alpha()) return direct;

		RefactoredPatternRule refactored =
				PatternRuleRefactorer.tryRefactor(left, right);
		if (refactored == null) return new Threshold(-1, null);
		Threshold transformed = computeAlpha(refactored.left(), refactored.right());
		SpecialRuleCertificate certificate = transformed.certificate() instanceof SpecialRuleCertificate special ?
				new SpecialRuleCertificate(special.coefficients(), refactored) : null;
		return new Threshold(transformed.alpha(), certificate);
	}

	/**
	 * Computes the <code>alpha</code> threshold of a non-fact rule.
	 *
	 * @param left the left-hand side
	 * @param right the right-hand side
	 * @return the threshold and retained certificate, with a negative threshold upon failure
	 */
	private static Threshold computeAlpha(
			SimplePatternTerm left, SimplePatternTerm right) {

		Term leftBase = left.getBaseTerm();
		Term rightBase = right.getBaseTerm();
		Substitution leftHatFunctionSubstitution =
				left.getPatternSubstitution().getHatFunctionSubstitution();
		Substitution rightHatFunctionSubstitution =
				right.getPatternSubstitution().getHatFunctionSubstitution();

		Substitution renaming = new Substitution();
		if (!leftBase.isVariantOf(rightBase, renaming)) return new Threshold(-1, null);
		if (!leftHatFunctionSubstitution.getDomain()
				.containsAll(leftBase.getVariables())) return new Threshold(-1, null);

		Substitution renamedLeftHatFunctionSubstitution =
				leftHatFunctionSubstitution.renameWith(renaming);
		return computeAlphaFromSubstitutions(
				renamedLeftHatFunctionSubstitution,
				rightHatFunctionSubstitution);
	}

	/**
	 * Computes alpha from compatible hat-function substitutions.
	 *
	 * @param renamedLeft the renamed left substitution
	 * @param right the right substitution
	 * @return the threshold and retained certificate, with a negative threshold upon failure
	 */
	private static Threshold computeAlphaFromSubstitutions(
			Substitution renamedLeft,
			Substitution right) {

		SpecialRuleCoefficients coefficients =
				SpecialRuleCoefficientExtractor.extract(
						renamedLeft,
						right);
		if (coefficients != null) return new Threshold(coefficients.computeAlpha(), new SpecialRuleCertificate(coefficients, null));

		LinearSystem linearSystem = PatternLinearSystemBuilder.tryBuild(
				renamedLeft,
				right);
		if (linearSystem == null || !linearSystem.solve()) return new Threshold(-1, null);
		return new Threshold(0, linearSystem.findUnaryCertificate());
	}

	/**
	 * A threshold with special-rule data or a direct unary affine certificate.
	 *
	 * @param alpha the threshold, or -1 upon failure
	 * @param certificate the retained data, or null for failure or an unsupported proof
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Threshold(int alpha, PatternNonTerminationCertificate certificate) {}

	/** Prevents instantiation of this utility class. */
	private PatternNonTerminationAnalyzer() {
	}
}
