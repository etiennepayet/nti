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

package fr.univreunion.nti.program.lp.patternunfolding;

import static org.junit.jupiter.api.Assertions.*;

import java.util.List;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.HatFunction;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.HatFunctionSymbol;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks diagonal restriction independently of certificate analysis and guards
 * against losing coefficients, residual sharing or extraction bounds.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class LpPatternWitnessTermsTest {
	/**
	 * Both pumping coefficients contribute to the diagonal, while the closing
	 * coefficient remains unchanged. Concrete unary instances check the result.
	 */
	@Test
	void sumsAllCoefficientsAndPreservesClosingPower() {
		Term zero = new Function(FunctionSymbol.intern("0", 0), List.of());
		SimplePatternTerm source = pattern(new Variable(), hat(zero, List.of(2, 3, 1)));
		String before = source.toString();
		SimplePatternTerm diagonal = LpPatternWitnessTerms.diagonal(source);
		assertNotNull(diagonal);
		assertEquals(1, diagonal.getArity());
		HatFunction power = assertInstanceOf(HatFunction.class, diagonal.getUpsilon().get(0));
		assertEquals(List.of(5, 1), power.getExponents());
		for (int n = 0; n < 4; n++) {
			String value = "s(".repeat(5 * n + 1) + "0" + ")".repeat(5 * n + 1);
			assertEquals("p(" + value + "," + value + ")", diagonal.instantiateAt(n).toString());
		}
		assertEquals(before, source.toString());
	}

	/**
	 * Restricting both sides separately retains the same residual variable and
	 * repeated base variables, rather than silently renaming either endpoint.
	 */
	@Test
	void preservesResidualSharingBetweenSides() {
		Variable shared = new Variable();
		Variable leftBase = new Variable();
		Variable rightBase = new Variable();
		SimplePatternTerm left = LpPatternWitnessTerms.diagonal(pattern(leftBase, hat(shared, List.of(1, 2, 0))));
		SimplePatternTerm right = LpPatternWitnessTerms.diagonal(pattern(rightBase, hat(shared, List.of(2, 1, 1))));
		assertNotNull(left);
		assertNotNull(right);
		assertSame(leftBase, left.getBaseTerm().get(0));
		assertSame(leftBase, left.getBaseTerm().get(1));
		assertSame(rightBase, right.getBaseTerm().get(0));
		assertSame(shared, assertInstanceOf(HatFunction.class, left.getUpsilon().get(0)).getArgument());
		assertSame(shared, assertInstanceOf(HatFunction.class, right.getUpsilon().get(0)).getArgument());
	}

	/** Declines excess arity, oversized coefficients and coefficient-sum overflow. */
	@Test
	void boundsArityAndCoefficientArithmetic() {
		Variable residual = new Variable();
		assertThrows(LpPatternWitnessTerms.Unavailable.class,
				() -> LpPatternWitnessTerms.checkAll(List.of(hat(residual, List.of(1, 1, 1, 0)))));
		assertThrows(LpPatternWitnessTerms.Unavailable.class,
				() -> LpPatternWitnessTerms.checkAll(List.of(hat(residual, List.of(4096, 1, 0)))));
		assertThrows(ArithmeticException.class,
				() -> LpPatternWitnessTerms.checkAll(List.of(hat(residual, List.of(Integer.MAX_VALUE, 1, 0)))));
	}

	/** Interrupted extraction declines without consuming the thread's interrupt flag. */
	@Test
	void preservesInterruption() {
		SimplePatternTerm source = pattern(new Variable(), hat(new Variable(), List.of(1, 1, 0)));
		Thread.currentThread().interrupt();
		try {
			assertThrows(LpPatternWitnessTerms.Unavailable.class, () -> LpPatternWitnessTerms.diagonal(source));
		} finally {
			assertTrue(Thread.interrupted());
		}
		assertNotNull(LpPatternWitnessTerms.diagonal(source));
	}

	/**
	 * Builds a context power with the supplied formal and closing coefficients.
	 *
	 * @param argument the residual argument
	 * @param exponents the formal coefficients followed by the constant
	 * @return the symbolic successor-context power
	 */
	private static HatFunction hat(Term argument, List<Integer> exponents) {
		Variable hole = new Variable();
		Function context = new Function(FunctionSymbol.intern("s", 1), List.of(hole));
		return new HatFunction(HatFunctionSymbol.intern(context, hole), argument, exponents);
	}

	/**
	 * Builds a simple predicate with repeated occurrences of one base variable.
	 *
	 * @param variable the shared base variable
	 * @param image its symbolic image
	 * @return the resulting pattern
	 */
	private static SimplePatternTerm pattern(Variable variable, Term image) {
		Substitution substitution = new Substitution();
		substitution.add(variable, image);
		SimplePatternSubstitution simple = SimplePatternSubstitution.tryBuildTakingOwnership(substitution);
		assertNotNull(simple);
		SimplePatternTerm result = SimplePatternTerm.tryBuild(
				new Function(FunctionSymbol.intern("p", 2), List.of(variable, variable)), simple);
		assertNotNull(result);
		return result;
	}
}
