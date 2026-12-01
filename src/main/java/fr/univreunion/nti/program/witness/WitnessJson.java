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
import java.util.stream.Collectors;

/**
 * Serializes witness data without using the human-readable proof text.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class WitnessJson {
	/** Prevents instantiation of this utility class. */
	private WitnessJson() {}

	/**
	 * Serializes a witness as a JSON object.
	 *
	 * @param witness the witness to serialize
	 * @param inputSha256 the lowercase SHA-256 digest of the original input bytes
	 * @return the version 1 JSON object followed by a newline
	 * @throws IllegalArgumentException if the digest is missing or malformed
	 */
	public static String serialize(DerivationWitness witness, String inputSha256) {
		if (inputSha256 == null || !inputSha256.matches("[0-9a-f]{64}"))
			throw new IllegalArgumentException("input_sha256 must contain exactly 64 lowercase hexadecimal digits");
		return "{\n  \"format_version\": 1,\n  \"input_sha256\": " + quote(inputSha256) +
				",\n  " + quote(witness.strategy().field()) + ": " +
				quote(witness.strategy().value()) + ",\n  \"start\": " +
				quote(witness.start()) + ",\n  \"stem\": " + actions(witness.stem()) +
				",\n  \"loop\": [" + witness.loop().stream()
						.map(WitnessJson::actions).collect(Collectors.joining(", ")) +
				"],\n  \"loop_prefix\": " + quote(witness.loopPrefix()) + "\n}\n";
	}

	/**
	 * Serializes a sequence of actions as a JSON array.
	 *
	 * @param actions the actions in execution order
	 * @return the JSON array of action strings
	 */
	private static String actions(List<WitnessAction> actions) {
		return actions.stream().map(action -> quote(action.toString()))
				.collect(Collectors.joining(", ", "[", "]"));
	}

	/**
	 * Escapes JSON strings, including control characters in input symbols.
	 *
	 * @param value the string to escape
	 * @return the escaped string enclosed in double quotes
	 */
	private static String quote(String value) {
		StringBuilder result = new StringBuilder("\"");
		for (int i = 0; i < value.length(); i++) {
			char c = value.charAt(i);
			if (c == '"' || c == '\\')
				result.append('\\').append(c);
			else if (c < 0x20 || Character.isSurrogate(c))
				result.append(String.format("\\u%04x", (int) c));
			else result.append(c);
		}
		return result.append('"').toString();
	}
}
