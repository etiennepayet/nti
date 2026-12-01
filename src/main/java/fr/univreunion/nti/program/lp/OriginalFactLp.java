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

package fr.univreunion.nti.program.lp;

import fr.univreunion.nti.term.Function;

/**
 * A fresh unfolded variant of one original fact, retaining its input identity.
 * Facts obtained by semantic unfolding do not use this class.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class OriginalFactLp extends UnfoldedRuleLp {
	/** Input fact identity, independently checked during witness export. */
	private final RuleLp original;

	/**
	 * Stores a fact and its origin.
	 *
	 * @param head the current fact head
	 * @param iteration the unfolding iteration
	 * @param original the input fact
	 */
	private OriginalFactLp(Function head, int iteration, RuleLp original) {
		super(head, iteration);
		this.original = original;
	}

	/**
	 * Lifts an original fact into the unfolding domain.
	 *
	 * @param original the input fact
	 * @param iteration the unfolding iteration
	 * @return a fresh tracked variant
	 * @throws IllegalArgumentException if the clause is not a fact
	 */
	public static OriginalFactLp fromOriginal(RuleLp original, int iteration) {
		if (!original.isFact()) throw new IllegalArgumentException("An original fact must have an empty body");
		return new OriginalFactLp((Function) original.getHead().deepCopy(), iteration, original);
	}

	/**
	 * Returns the retained input identity, not a reconstructed clause.
	 *
	 * @return the original fact
	 */
	public RuleLp getOriginalFact() {
		return this.original;
	}

	/**
	 * Copies the current specialized head without losing its origin.
	 *
	 * @param iteration the iteration assigned to the copy
	 * @return the fresh copy
	 */
	@Override
	public OriginalFactLp deepCopy(int iteration) {
		return new OriginalFactLp((Function) getHead().deepCopy(), iteration, this.original);
	}

	/**
	 * Preserves the iteration and original identity when copying.
	 *
	 * @return the fresh copy
	 */
	@Override
	public OriginalFactLp deepCopy() {
		return deepCopy(getIteration());
	}
}
