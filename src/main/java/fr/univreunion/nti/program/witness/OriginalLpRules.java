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

import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.Lp;

/**
 * Input-order numbering for witnesses over the original logic program.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class OriginalLpRules {
	/** Prevents instantiation of this utility class. */
	private OriginalLpRules() {}

	/**
	 * Returns the input-order number of a rule, comparing rules by identity.
	 * Identity is intentional: a derived or copied rule needs provenance.
	 *
	 * @param original the original logic program
	 * @param rule the rule whose number is requested
	 * @return the one-based number of the first identical rule in the logic program
	 * @throws IllegalArgumentException if the rule does not belong to the logic program
	 */
	public static int numberOf(Lp original, RuleLp rule) {
		int number = 1;
		for (RuleLp candidate : original) {
			if (candidate == rule) return number;
			number++;
		}
		throw new IllegalArgumentException("Witness clause does not belong to the original logic program");
	}
}
