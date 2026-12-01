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

import java.util.Map;
import java.util.Objects;

import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * The two sides produced by pattern-rule refactoring. Their variables retain
 * their identity with respect to the original rule; copying both rules must
 * use the same map. The sides are candidates, not an equivalence certificate.
 *
 * @param left the refactored left pattern
 * @param right the refactored right pattern
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record RefactoredPatternRule(
		SimplePatternTerm left,
		SimplePatternTerm right) {
	/**
	 * Retains two non-null refactored sides.
	 *
	 * @param left the refactored left pattern
	 * @param right the refactored right pattern
	 */
	public RefactoredPatternRule {
		Objects.requireNonNull(left);
		Objects.requireNonNull(right);
	}

	/**
	 * Copies both sides using the original rule's shared variable map.
	 *
	 * @param copies the map already used for the original sides
	 * @return the copied pair of refactored sides
	 */
	public RefactoredPatternRule deepCopy(Map<Term, Term> copies) {
		return new RefactoredPatternRule(this.left.deepCopy(copies), this.right.deepCopy(copies));
	}
}
