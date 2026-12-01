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

import java.util.Objects;

/**
 * Original SLD actions, suffix annotations and finite fact scope boundaries.
 * A fact scope starts at the current leftmost goal and must end after that
 * goal and its descendants have all been resolved, leaving its suffix intact.
 * Projections instead leave the original body's suffix pending
 * behind the infinite leftmost continuation; they cannot certify a fact.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public sealed interface LpDerivationStep {
	/**
	 * An occurrence of an original clause, requiring a fresh variant at replay.
	 *
	 * @param rule the original input object
	 * @param firstProjection whether only the first body atom continues the macro,
	 * with the remaining atoms retained as pending suffix goals
	 */
	record Clause(RuleLp rule, boolean firstProjection) implements LpDerivationStep {
		/**
		 * Requires an actual clause identity.
		 *
		 * @param rule the original clause
		 * @param firstProjection whether its first body atom is projected
		 */
		public Clause { Objects.requireNonNull(rule); }

		/**
		 * Records an ordinary clause application with no deferred suffix.
		 *
		 * @param rule the original clause
		 */
		public Clause(RuleLp rule) { this(rule, false); }
	}

	/**
	 * Defers the suffix after complete resolution of a clause's prefix. Exactly
	 * one active goal must precede these atoms; none of them is discarded.
	 * This event is forbidden inside a finite fact derivation.
	 *
	 * @param goals the positive number of newly deferred goals
	 */
	record DeferSuffix(int goals) implements LpDerivationStep {
		/**
		 * Requires a nonempty suffix.
		 *
		 * @param goals the number of newly deferred goals
		 */
		public DeferSuffix {
			if (goals <= 0) throw new IllegalArgumentException("A deferred suffix must be nonempty");
		}
	}

	/** Boundaries enclosing the complete derivation of one fact application. */
	enum Boundary implements LpDerivationStep {
		BEGIN_FACT,
		END_FACT
	}
}
