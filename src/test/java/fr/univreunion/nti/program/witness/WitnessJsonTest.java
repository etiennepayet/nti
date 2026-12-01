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

import static org.junit.jupiter.api.Assertions.*;

import java.util.ArrayList;
import java.util.List;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.term.Position;

/**
 * Tests the witness model and its JSON serialization.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class WitnessJsonTest {
    /** Rejects missing or noncanonical mandatory input identities. */
    @Test
    void rejectMalformedInputDigests() {
        DerivationWitness witness = DerivationWitness.rewritingLoop(
                "f(a)", List.of(new WitnessAction(1, "root")), "root");
        assertThrows(IllegalArgumentException.class, () -> WitnessJson.serialize(witness, null));
        for (String digest : List.of("", "a".repeat(63), "a".repeat(65),
                "A".repeat(64), "g".repeat(64), "0".repeat(64) + "\n"))
            assertThrows(IllegalArgumentException.class, () -> WitnessJson.serialize(witness, digest));
    }

	/**
	 * Checks JSON field names and the representation of multiple loop blocks.
	 */
	@Test
	void serializeStemAndSeveralBlocksInTheDocumentFormat() {
		DerivationWitness witness = new DerivationWitness(
				DerivationWitness.Strategy.REWRITING, "f(0)",
				List.of(new WitnessAction(2, "1.2")),
				List.of(List.of(new WitnessAction(1, "root")),
						List.of(new WitnessAction(3, "any"))), "1");
		assertEquals("""
				{
				  "format_version": 1,
				  "input_sha256": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
				  "rewriting_strategy": "no_strategy",
				  "start": "f(0)",
				  "stem": ["(r2,1.2)"],
				  "loop": [["(r1,root)"], ["(r3,any)"]],
				  "loop_prefix": "1"
				}
				""", WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"));
	}

	/**
	 * Checks JSON escaping of special characters in the starting term.
	 */
	@Test
	void escapeQuotesBackslashesControlsAndUnicodeWithoutChangingTheTerm() {
		String json = WitnessJson.serialize(DerivationWitness.rewritingLoop(
				"f(\"\\\n\t\u0000é😀)", List.of(new WitnessAction(1, "any")), "root"), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
		assertTrue(json.contains("\"start\": \"f(\\\"\\\\\\u000a\\u0009\\u0000é\\ud83d\\ude00)\""));
	}

	/**
	 * Checks conversion of root and multi-digit position indices.
	 */
	@Test
	void convertZeroBasedPositionsIncludingMultiDigitIndices() {
		assertEquals("root", WitnessAction.formatPosition(new Position()));
		assertEquals("1.12", WitnessAction.formatPosition(new Position(0).addLast(11)));
		assertEquals("2147483648", WitnessAction.formatPosition(new Position(Integer.MAX_VALUE)));
		assertThrows(IllegalArgumentException.class,
				() -> WitnessAction.formatPosition(new Position(-1)));
	}

	/**
	 * Checks long valid and invalid positions without recursive regex matching.
	 */
	@Test
	void validateLongPositionsWithoutStackOverflow() {
		for (String position : List.of("1.".repeat(20_000) + "12", "9".repeat(20_000))) {
			assertEquals(position, new WitnessAction(1, position).position());
			assertEquals(position, DerivationWitness.rewritingLoop(
					"f(a)", List.of(new WitnessAction(1, "root")), position).loopPrefix());
			for (String suffix : List.of(".", ".0", "x"))
				assertThrows(IllegalArgumentException.class,
						() -> new WitnessAction(1, position + suffix));
		}
	}

	/**
	 * Checks that invalid action positions and loop blocks are rejected.
	 */
	@Test
	void rejectMalformedActionsAndEmptyBlocks() {
		for (String position : List.of("", "0", "1.0", "1.", "[1,2]", "root.1",
				"01", "1.02", ".1", "1..2", "1.٢", "1２", "1\n", " root"))
			assertThrows(IllegalArgumentException.class, () -> new WitnessAction(1, position));
		assertThrows(IllegalArgumentException.class, () -> new WitnessAction(1, null));
		assertThrows(IllegalArgumentException.class, () -> new WitnessAction(0, "root"));
		assertThrows(IllegalArgumentException.class, () -> DerivationWitness.rewritingLoop(
				"f(a)", List.of(), "root"));
		assertThrows(IllegalArgumentException.class, () -> DerivationWitness.rewritingLoop(
				"f(a)", List.of(new WitnessAction(1, "root")), "any"));
	}

	/**
	 * Checks that later list mutations do not alter a witness.
	 */
	@Test
	void retainImmutableSnapshotsOfAllBlocks() {
		List<WitnessAction> block = new ArrayList<>(List.of(new WitnessAction(1, "root")));
		List<List<WitnessAction>> loop = new ArrayList<>(List.of(block));
		DerivationWitness witness = new DerivationWitness(
				DerivationWitness.Strategy.REWRITING, "f(a)", block, loop, "root");
		block.clear();
		loop.clear();
		assertEquals(1, witness.stem().size());
		assertEquals(1, witness.loop().getFirst().size());
	}

	/**
	 * Checks the strategy field and position constraints for leftmost selection.
	 */
	@Test
	void supportLeftmostSyntaxWithoutClaimingLpProofExport() {
		DerivationWitness witness = new DerivationWitness(
				DerivationWitness.Strategy.LEFTMOST, "p(X)", List.of(),
				List.of(List.of(new WitnessAction(1, "1"))), "root");
		assertTrue(WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad").contains("\"selection_strategy\": \"leftmost\""));
		assertThrows(IllegalArgumentException.class, () -> new DerivationWitness(
				DerivationWitness.Strategy.LEFTMOST, "p(X)", List.of(),
				List.of(List.of(new WitnessAction(1, "root"))), "root"));
		assertThrows(IllegalArgumentException.class, () -> new DerivationWitness(
				DerivationWitness.Strategy.LEFTMOST, "p(X)", List.of(),
				List.of(List.of(new WitnessAction(1, "1"))), "1"));
	}
}
