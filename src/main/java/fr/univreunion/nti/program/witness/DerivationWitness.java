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

import java.util.List;
import java.util.Objects;

/**
 * An immutable nontermination witness in the format of nonterm-witness.tex.
 * Each pass repeats the first block positively and the other blocks zero or
 * more times. The prefix is raised to the pass number, not the step number.
 * Construction checks syntax only; the producing proof must justify an
 * infinite derivation following these actions.
 *
 * @param strategy the rewriting or selection strategy
 * @param start the textual starting term or singleton query
 * @param stem the actions executed once before the loop
 * @param loop the nonempty list of nonempty action blocks
 * @param loopPrefix the precise position prefixed once more after each pass
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record DerivationWitness(
		Strategy strategy, String start, List<WitnessAction> stem,
		List<List<WitnessAction>> loop, String loopPrefix) {

	/**
	 * Operational semantics supported by the witness format.
	 *
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	public enum Strategy {
		REWRITING("rewriting_strategy", "no_strategy"),
		LEFTMOST("selection_strategy", "leftmost");

		private final String field;
		private final String value;

		/**
		 * Builds a strategy with its JSON representation.
		 *
		 * @param field the JSON field naming the kind of strategy
		 * @param value the JSON value identifying the strategy
		 */
		Strategy(String field, String value) {
			this.field = field;
			this.value = value;
		}

		/**
		 * Returns the JSON field naming the kind of strategy.
		 *
		 * @return the strategy field name
		 */
		String field() { return this.field; }

		/**
		 * Returns the JSON value identifying the strategy.
		 *
		 * @return the strategy value
		 */
		String value() { return this.value; }
	}

	/**
	 * Builds a witness, checking its syntax and copying its action lists.
	 *
	 * @param strategy the rewriting or selection strategy
	 * @param start the textual starting term or singleton query
	 * @param stem the actions executed once before the loop
	 * @param loop the nonempty list of nonempty action blocks
	 * @param loopPrefix the precise position prefixed once more after each pass
	 * @throws IllegalArgumentException if the starting state is missing or blank,
	 * a loop block or the loop is empty, the prefix is invalid, or the positions
	 * are incompatible with leftmost selection
	 */
	public DerivationWitness {
		Objects.requireNonNull(strategy);
		if (start == null || start.isBlank())
			throw new IllegalArgumentException("A witness needs a starting state");
		stem = List.copyOf(stem);
		loop = loop.stream().map(List::copyOf).toList();
		if (loop.isEmpty() || loop.stream().anyMatch(List::isEmpty))
			throw new IllegalArgumentException("A loop needs nonempty blocks");
		if (WitnessAction.isInvalidPrecisePosition(loopPrefix))
			throw new IllegalArgumentException("The loop prefix must be a precise position");
		if (strategy == Strategy.LEFTMOST) {
			if (!"root".equals(loopPrefix))
				throw new IllegalArgumentException("LP witnesses require an empty prefix");
			checkLeftmost(stem);
			loop.forEach(DerivationWitness::checkLeftmost);
		}
	}

	/**
	 * Checks that the actions permit selection of the first atom only.
	 *
	 * @param actions the actions to check
	 * @throws IllegalArgumentException if a precise position is not atom index one
	 */
	private static void checkLeftmost(List<WitnessAction> actions) {
		for (WitnessAction action : actions)
			if (!"1".equals(action.position()) && !"any".equals(action.position()))
				throw new IllegalArgumentException("Leftmost selection requires atom index 1");
	}

	/**
	 * Builds a single repeating rewrite derivation, with no stem.
	 *
	 * @param start the textual starting term
	 * @param actions the nonempty block of rewrite actions
	 * @param loopPrefix the precise position prefixed once more after each pass
	 * @return the rewrite witness
	 */
	public static DerivationWitness rewritingLoop(
			String start, List<WitnessAction> actions, String loopPrefix) {
		return new DerivationWitness(
				Strategy.REWRITING, start, List.of(), List.of(actions), loopPrefix);
	}
}
