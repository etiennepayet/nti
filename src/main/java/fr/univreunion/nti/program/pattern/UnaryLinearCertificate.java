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
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Natural affine continuation for a direct unary linear-system proof:
 * q(n) = p(multiplier*n + offset) for every natural n. This record retains
 * only the proposed coefficients; validation reconstructs the original
 * pattern constraints. Refactored and multi-parameter proofs are excluded.
 *
 * @param multiplier the nonnegative coefficient of the current parameter
 * @param offset the nonnegative constant of the next parameter
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record UnaryLinearCertificate(int multiplier, int offset) implements PatternNonTerminationCertificate {
	/**
	 * Builds an immutable candidate without claiming validity for a pattern.
	 *
	 * @param multiplier the nonnegative parameter multiplier
	 * @param offset the nonnegative constant
	 * @throws IllegalArgumentException if either coefficient is negative
	 */
	public UnaryLinearCertificate {
		if (multiplier < 0 || offset < 0)
			throw new IllegalArgumentException("Negative affine continuation coefficient");
	}

	/**
	 * Reconstructs the direct linear constraints from both original sides and
	 * verifies every equation in wide arithmetic. No refactoring is attempted.
	 * Contexts and embedded ground terms must agree, and base renaming must
	 * respect repeated variables. The caller bounds term size before validation.
	 *
	 * @param left the original left pattern
	 * @param right the original right pattern
	 * @return true if these coefficients prove the direct unary continuation
	 */
	public boolean validates(SimplePatternTerm left, SimplePatternTerm right) {
		if (left == null || right == null || left.getArity() > 1 || right.getArity() > 1) return false;
		Substitution renaming = new Substitution();
		if (!left.getBaseTerm().isVariantOf(right.getBaseTerm(), renaming)) return false;
		Substitution lhs = left.getPatternSubstitution().getHatFunctionSubstitution();
		if (!lhs.getDomain().containsAll(left.getBaseTerm().getVariables())) return false;
		LinearSystem system = PatternLinearSystemBuilder.tryBuild(lhs.renameWith(renaming),
				right.getPatternSubstitution().getHatFunctionSubstitution());
		return system != null && system.acceptsUnaryCertificate(this);
	}

	/**
	 * Shares this immutable certificate when the enclosing pattern is copied.
	 *
	 * @param copies the enclosing pattern's term-copy map
	 * @return this certificate, which contains no terms or variables
	 */
	@Override
	public UnaryLinearCertificate deepCopy(Map<Term, Term> copies) {
		return this;
	}
}
