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

package fr.univreunion.nti.program.trs.patternunfolding;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.HashMap;
import java.util.Map;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Checks universal context-power matching, including cases where finite
 * agreement would incorrectly suggest a symbolic identity.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class PatternWitnessTermsTest {
	/**
	 * Recovers a parameter-dependent residual from unequal context powers.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void cancelsPowersAndRetainsTheResidualParameter() throws IOException {
		Map<String, Variable> variables = new HashMap<>();
		Term left = symbolic("f(X){X->s(X)}{X->s(U)}", variables);
		Term right = new ParserString().parseTerm("out(U)", variables);
		Term target = symbolic("f(Y){Y->s(s(Y))}{Y->s(0)}");
		Term result = PatternWitnessTerms.rewrite(target, left, right, new Position());
		assertTrue(result.deepEquals(symbolic("out(Y){Y->s(Y)}{Y->0}")));
		Term affine = PatternWitnessTerms.reindex(symbolic("f(Y){Y->s(Y)}{Y->s(0)}"), 2, 3);
		assertTrue(affine.deepEquals(symbolic("f(Y){Y->s(s(Y))}{Y->s(s(s(s(0))))}")));
	}

	/**
	 * Exposes a guaranteed ordinary layer but refuses a layer absent at index zero.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exposesOnlyGuaranteedContextLayers() throws IOException {
		RuleTrs rule = new ParserString().parseTrsRule("f(s(X)) -> out(X)", new HashMap<>());
		Term positive = symbolic("f(Y){Y->s(Y)}{Y->s(0)}");
		Term zero = symbolic("f(Y){Y->s(Y)}{Y->0}");
		assertTrue(PatternWitnessTerms.rewrite(positive, rule.getLeft(), rule.getRight(), new Position())
				.deepEquals(symbolic("out(Y){Y->s(Y)}{Y->0}")));
		assertThrows(PatternWitnessTerms.Unavailable.class,
				() -> PatternWitnessTerms.rewrite(zero, rule.getLeft(), rule.getRight(), new Position()));
	}

	/**
	 * Rejects negative affine differences and preserves repeated-variable equality.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void rejectsNegativeResidualsAndInconsistentSharing() throws IOException {
		Term left = symbolic("f(X){X->s(s(X))}{X->0}");
		Term right = symbolic("ok{}{}");
		Term target = symbolic("f(Y){Y->s(Y)}{Y->s(0)}");
		assertThrows(PatternWitnessTerms.Unavailable.class,
				() -> PatternWitnessTerms.rewrite(target, left, right, new Position()));
		Term needsOffset = symbolic("f(X){X->s(X)}{X->s(0)}");
		Term lacksOffset = symbolic("f(Y){Y->s(s(Y))}{Y->0}");
		assertThrows(PatternWitnessTerms.Unavailable.class,
				() -> PatternWitnessTerms.rewrite(lacksOffset, needsOffset, right, new Position()));
		RuleTrs shared = new ParserString().parseTrsRule("pair(X,X) -> out(X)", new HashMap<>());
		Term different = symbolic("pair(X,Y){X->s(X),Y->s(Y)}{X->0,Y->s(0)}");
		assertThrows(PatternWitnessTerms.Unavailable.class, () -> PatternWitnessTerms.rewrite(
				different, shared.getLeft(), shared.getRight(), new Position()));
		Term equal = symbolic("pair(X,X){X->s(X)}{X->0}");
		assertTrue(PatternWitnessTerms.rewrite(equal, shared.getLeft(), shared.getRight(), new Position())
				.deepEquals(symbolic("out(Y){Y->s(Y)}{Y->0}")));
	}

	/**
	 * Declines negative transformations and checked exponent overflow.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void boundsAffineArithmetic() throws IOException {
		Term term = symbolic("f(X){X->s(s(X))}{X->0}");
		assertThrows(PatternWitnessTerms.Unavailable.class, () -> PatternWitnessTerms.reindex(term, -1, 0));
		assertThrows(ArithmeticException.class, () -> PatternWitnessTerms.reindex(term, Integer.MAX_VALUE, 0));
		assertThrows(ArithmeticException.class, () -> PatternWitnessTerms.reindex(term, 1, Integer.MAX_VALUE));
	}

	/**
	 * Parses and normalizes a symbolic term with fresh variables.
	 *
	 * @param text the simple pattern syntax
	 * @return its normalized upsilon term
	 * @throws IOException if parsing fails
	 */
	private static Term symbolic(String text) throws IOException {
		return symbolic(text, new HashMap<>());
	}

	/**
	 * Parses and normalizes a symbolic term while retaining the supplied variable identities.
	 *
	 * @param text the simple pattern syntax
	 * @param variables the shared parser variable map
	 * @return its normalized upsilon term
	 * @throws IOException if parsing fails
	 */
	private static Term symbolic(String text, Map<String, Variable> variables) throws IOException {
		return PatternWitnessTerms.reindex(new ParserString().parseSimplePatternTerm(text, variables).getUpsilon(), false, 0);
	}
}
