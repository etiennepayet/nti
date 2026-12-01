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

import java.util.StringJoiner;
import java.util.regex.Pattern;

import fr.univreunion.nti.term.Position;

/**
 * An original-program rule applied at a precise position or at {@code any}.
 *
 * @param ruleNumber the one-based number of the original rule
 * @param position a precise witness position or {@code any}
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record WitnessAction(int ruleNumber, String position) {

	/** Possessive repetitions avoid backtracking and stack growth on long paths. */
	private static final Pattern PRECISE_POSITION =
			Pattern.compile("root|[1-9]\\d*+(?:\\.[1-9]\\d*+)*+");

	/**
	 * Builds an action after checking its rule number and position syntax.
	 *
	 * @param ruleNumber the one-based number of the original rule
	 * @param position a precise witness position or {@code any}
	 * @throws IllegalArgumentException if the rule number is not positive
	 * or the position syntax is invalid
	 */
	public WitnessAction {
		if (ruleNumber < 1)
			throw new IllegalArgumentException("Rule numbers must start at one");
		if (!"any".equals(position) && isInvalidPrecisePosition(position))
			throw new IllegalArgumentException("Invalid witness position: " + position);
	}

	/**
	 * Converts an NTI position (zero-based) to a witness position (one-based).
	 *
	 * @param position the internal NTI position
	 * @return the dot-separated witness position, or {@code root} if empty
	 * @throws IllegalArgumentException if an internal index is negative
	 */
	public static String formatPosition(Position position) {
		if (position.isEmpty()) return "root";
		StringJoiner result = new StringJoiner(".");
		for (Integer index : position) {
			if (index < 0)
				throw new IllegalArgumentException("Negative position index");
			result.add(Long.toString(index.longValue() + 1));
		}
		return result.toString();
	}

	/**
	 * Builds an action at the specified internal NTI position.
	 *
	 * @param ruleNumber the one-based number of the original rule
	 * @param position the internal zero-based position
	 * @return the action with its converted witness position
	 */
	public static WitnessAction at(int ruleNumber, Position position) {
		return new WitnessAction(ruleNumber, formatPosition(position));
	}

	/**
	 * Checks whether a string fails the syntax of a precise witness position.
	 *
	 * @param position the string to check, possibly {@code null}
	 * @return {@code true} if the string is neither {@code root} nor a sequence
	 * of dot-separated positive ASCII indices without leading zeros
	 */
	static boolean isInvalidPrecisePosition(String position) {
		return position == null || !PRECISE_POSITION.matcher(position).matches();
	}

	/**
	 * Returns this action in the concrete witness syntax.
	 *
	 * @return the action string {@code (rN,p)}
	 */
	@Override
	public String toString() {
		return "(r" + this.ruleNumber + "," + this.position + ")";
	}
}
