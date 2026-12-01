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

package fr.univreunion.nti;

import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.LinkOption;
import java.nio.file.Path;
import java.util.Optional;

import fr.univreunion.nti.program.Program;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessJson;

/**
 * Writes the winning proof's witness without changing the proof result.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class WitnessExporter {
	/** Prevents instantiation of this utility class. */
	private WitnessExporter() {}

	/**
	 * Refuses an existing output, including the input itself or a symbolic link.
	 *
	 * @param destination the requested output path
	 * @throws IOException if the destination already exists
	 */
	static void checkDestination(Path destination) throws IOException {
		if (Files.exists(destination, LinkOption.NOFOLLOW_LINKS))
			throw new IOException("JSON witness destination already exists: " + destination);
	}

	/**
	 * Writes an available nontermination witness to a new JSON file.
	 * Reports the absence of an exportable witness without creating a file
	 * or changing the proof result.
	 *
	 * @param proof the winning proof
	 * @param original the original program used to identify witness rules
	 * @param inputSha256 the digest of the exact original input bytes
	 * @param destination the requested output path
	 * @param printer the printer receiving export diagnostics
	 * @throws IOException if creating, writing, moving or cleaning up the
	 * witness file fails
	 */
	static void export(Proof proof, Program original, String inputSha256, Path destination, Printer printer)
			throws IOException {
		if (proof.getResult() != Proof.ProofResult.NO) {
			printer.println("JSON witness not written: proof result is " + proof.getResult() + ".");
			return;
		}
		Optional<DerivationWitness> witness = proof.getArgument() == null ?
				Optional.empty() : proof.getArgument().getWitness(original);
		if (witness.isEmpty()) {
			String kind = proof.getArgument() == null ? "this proof" :
					proof.getArgument().getWitnessKind();
			printer.println("JSON witness unavailable for " + kind +
					"; the nontermination result remains NO. No file written.");
			return;
		}

		String json = WitnessJson.serialize(witness.orElseThrow(), inputSha256);
		Path target = destination.toAbsolutePath();
		Path temporary = Files.createTempFile(target.getParent(), ".nti-witness-", ".json");
		try {
			Files.writeString(temporary, json, StandardCharsets.UTF_8);
			// No REPLACE_EXISTING: also protects an output created during analysis.
			Files.move(temporary, target);
		} finally {
			Files.deleteIfExists(temporary);
		}
		printer.println("JSON witness written to " + destination);
	}
}
