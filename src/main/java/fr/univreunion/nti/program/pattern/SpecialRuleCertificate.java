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

import java.util.Map;
import java.util.Objects;

import fr.univreunion.nti.term.Term;

/**
 * Retained special-rule analysis, either direct or after refactoring.
 * Coefficients are immutable, whereas the optional refactored sides contain
 * mutable terms sharing variables with the original rule. Export must check
 * both their symbolic equivalence and the special-rule criterion again.
 * Linear-system proofs have no such certificate.
 *
 * @param coefficients the special-rule coefficients
 * @param refactoring the refactored sides, or null for a direct special rule
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record SpecialRuleCertificate(
		SpecialRuleCoefficients coefficients, RefactoredPatternRule refactoring) implements PatternNonTerminationCertificate {
	/**
	 * Retains analysis data without claiming to validate a derivation.
	 *
	 * @param coefficients the required special-rule coefficients
	 * @param refactoring refactored sides, or null for the direct criterion
	 */
	public SpecialRuleCertificate {
		Objects.requireNonNull(coefficients);
	}

	/**
	 * Copies mutable sides with the original rule's variable-copy map.
	 * A direct certificate can be shared because it contains only integers.
	 *
	 * @param copies the common map used when copying the original rule
	 * @return the copied certificate with preserved variable sharing
	 */
	@Override
	public SpecialRuleCertificate deepCopy(Map<Term, Term> copies) {
		return this.refactoring == null ? this :
				new SpecialRuleCertificate(this.coefficients, this.refactoring.deepCopy(copies));
	}
}
