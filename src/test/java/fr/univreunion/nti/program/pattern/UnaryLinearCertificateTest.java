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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with NTI. If not, see <https://www.gnu.org/licenses/>.
 */

package fr.univreunion.nti.program.pattern;

import static org.junit.jupiter.api.Assertions.*;

import org.junit.jupiter.api.Test;

/**
 * Checks exact natural affine solutions, including degenerate and large systems.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class UnaryLinearCertificateTest {
	/** Checks all rows, including redundant and zero rows. */
	@Test
	void extractsAndChecksRectangularSystems() {
		LinearSystem system = new LinearSystem(3, 1,
				new int[][] {{0}, {2}, {3}}, new int[][] {{0, 0}, {4, 2}, {6, 3}});
		assertTrue(system.solve());
		assertEquals(new UnaryLinearCertificate(2, 1), system.findUnaryCertificate());
		assertFalse(system.acceptsUnaryCertificate(new UnaryLinearCertificate(1, 1)));
		assertFalse(system.acceptsUnaryCertificate(new UnaryLinearCertificate(2, 0)));
	}

	/** Rejects nonintegral, negative and inconsistent solutions. */
	@Test
	void rejectsInvalidEquations() {
		for (int[][] rhs : new int[][][] {
				{{1, 0}, {2, 0}}, {{2, 1}, {4, 2}}, {{2, -2}, {4, -4}},
				{{2, 0}, {3, 0}}, {{2, 2}, {4, 0}}}) {
			LinearSystem system = new LinearSystem(2, 1, new int[][] {{2}, {4}}, rhs);
			assertNull(system.findUnaryCertificate());
		}
		assertNull(new LinearSystem(1, 1, new int[][] {{0}}, new int[][] {{1, 0}})
				.findUnaryCertificate());
		assertNull(new LinearSystem(1, 1, new int[][] {{0}}, new int[][] {{0, 1}})
				.findUnaryCertificate());
	}

	/** Keeps an unconstrained parameter positive and represents constant maps. */
	@Test
	void handlesDegenerateAndConstantMaps() {
		assertEquals(new UnaryLinearCertificate(1, 0), new LinearSystem(0, 1,
				new int[0][1], new int[0][2]).findUnaryCertificate());
		assertEquals(new UnaryLinearCertificate(1, 0), new LinearSystem(1, 1,
				new int[][] {{0}}, new int[][] {{0, 0}}).findUnaryCertificate());
		for (int offset : new int[] {0, 2})
			assertEquals(new UnaryLinearCertificate(0, offset), new LinearSystem(1, 1,
					new int[][] {{2}}, new int[][] {{0, 2 * offset}}).findUnaryCertificate());
	}

	/** Neither changes generic solvability nor retains non-unary certificates. */
	@Test
	void leavesOtherDimensionsUnsupported() {
		for (int dimension : new int[] {0, 2}) {
			LinearSystem system = new LinearSystem(0, dimension,
					new int[0][dimension], new int[0][dimension + 1]);
			assertTrue(system.solve());
			assertNull(system.findUnaryCertificate());
			assertFalse(system.acceptsUnaryCertificate(new UnaryLinearCertificate(1, 0)));
		}
	}

	/** Uses wide products and rejects negative certificate coefficients. */
	@Test
	void preventsOverflowAndNegativeCandidates() {
		LinearSystem system = new LinearSystem(1, 1,
				new int[][] {{Integer.MAX_VALUE}}, new int[][] {{1, 0}});
		assertFalse(system.acceptsUnaryCertificate(new UnaryLinearCertificate(Integer.MAX_VALUE, 0)));
		assertFalse(system.acceptsUnaryCertificate(new UnaryLinearCertificate(0, Integer.MAX_VALUE)));
		assertThrows(IllegalArgumentException.class, () -> new UnaryLinearCertificate(-1, 0));
		assertThrows(IllegalArgumentException.class, () -> new UnaryLinearCertificate(0, -1));
	}
}
