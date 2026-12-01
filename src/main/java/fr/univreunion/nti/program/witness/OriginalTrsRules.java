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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with NTI. If not, see <https://www.gnu.org/licenses/>.
 */

package fr.univreunion.nti.program.witness;

import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;

/**
 * Input-order numbering for direct proofs over the original TRS.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class OriginalTrsRules {
	/** Prevents instantiation of this utility class. */
	private OriginalTrsRules() {}

	/**
	 * Returns the input-order number of a rule, comparing rules by identity.
	 * Identity is intentional: a derived or copied rule needs provenance.
	 *
	 * @param original the original TRS
	 * @param rule the rule whose number is requested
	 * @return the one-based number of the first identical rule in the TRS
	 * @throws IllegalArgumentException if the rule does not belong to the TRS
	 */
	public static int numberOf(Trs original, RuleTrs rule) {
		int number = 1;
		for (RuleTrs candidate : original) {
			if (candidate == rule) return number;
			number++;
		}
		throw new IllegalArgumentException("Witness rule does not belong to the original TRS");
	}
}
