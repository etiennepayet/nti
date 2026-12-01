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

import fr.univreunion.nti.term.Function;

/**
 * The result of pattern nontermination analysis.
 *
 * @param nonTerminatingTerm the ground certificate, or null upon failure
 * @param alpha the threshold, or -1 upon failure
 * @param certificate retained special-rule or direct unary linear data, or null
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */

record PatternNonTerminationAnalysis(
		Function nonTerminatingTerm,
		int alpha,
		PatternNonTerminationCertificate certificate) {

	/**
	 * Returns coefficients only for a direct special-rule proof.
	 *
	 * @return direct coefficients, or null for other analyses
	 */
	SpecialRuleCoefficients directCoefficients() {
		SpecialRuleCertificate special = specialRuleCertificate();
		return special == null || special.refactoring() != null ? null : special.coefficients();
	}

	/**
	 * Selects the special-rule analysis without treating a linear proof as special.
	 *
	 * @return the special-rule certificate, or null for another proof kind
	 */
	SpecialRuleCertificate specialRuleCertificate() {
		return this.certificate instanceof SpecialRuleCertificate special ? special : null;
	}

	/**
	 * Returns an unsuccessful analysis result.
	 *
	 * @return the unsuccessful result
	 */
	static PatternNonTerminationAnalysis failure() {
		return new PatternNonTerminationAnalysis(null, -1, null);
	}
}
