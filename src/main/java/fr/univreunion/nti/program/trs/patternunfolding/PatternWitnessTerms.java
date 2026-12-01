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

package fr.univreunion.nti.program.trs.patternunfolding;

import java.io.Serial;
import java.util.ArrayList;
import java.util.List;

import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.HatFunction;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.HatFunctionSymbol;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Bounded manipulation of symbolic pattern terms on their common-parameter diagonal.
 * Hat symbols denote context powers, never ordinary rewrite positions.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class PatternWitnessTerms {
	/** Maximum symbolic or expanded node count per checked term. */
	private static final int MAX_SIZE = 4_096;
	/** Maximum symbolic or expanded term depth. */
	private static final int MAX_DEPTH = 64;

	/** Prevents instantiation. */
	private PatternWitnessTerms() {}

	/**
	 * Checks symbolic size, depth, term kinds, and unary ground contexts.
	 *
	 * @param term the term to inspect
	 * @throws Unavailable if unsupported or beyond the bounds
	 */
	static void check(Term term) {
		inspect(term, 0, new int[1]);
	}

	/**
	 * Checks both the compact symbolic term and the stored substitutions before
	 * copying a pattern. Compact exponents must not conceal oversized images.
	 *
	 * @param pattern the pattern to inspect
	 * @throws Unavailable if a stored component exceeds the bounds
	 */
	static void checkPattern(SimplePatternTerm pattern) {
		check(pattern.getBaseTerm());
		check(pattern.getUpsilon());
		int[] size = new int[1];
		for (Substitution substitution : pattern.getPatternSubstitution())
			for (var entry : substitution)
				inspect(entry.getValue(), 0, size);
	}

	/**
	 * Counts expanded symbolic nodes without traversing past the depth limit.
	 *
	 * @param term the current subterm
	 * @param depth its depth
	 * @param size the shared node counter
	 * @throws Unavailable if unsupported or beyond the bounds
	 */
	private static void inspect(Term term, int depth, int[] size) {
		if (term == null || depth > MAX_DEPTH || ++size[0] > MAX_SIZE ||
				Thread.currentThread().isInterrupted()) throw new Unavailable();
		switch (term) {
			case Variable ignored -> { /* No children. */ }
			case HatFunction hat -> inspectHat(hat, depth, size);
			case Function function -> {
				for (int i = 0; i < function.getRootSymbol().getArity(); i++)
					inspect(function.getChild(i), depth + 1, size);
			}
			default -> throw new Unavailable();
		}
	}

	/**
	 * Checks a power with at most two parameters and its ground context description.
	 *
	 * @param hat the context power
	 * @param depth its depth
	 * @param size the shared node counter
	 * @throws Unavailable if the context or power is unsupported
	 */
	private static void inspectHat(HatFunction hat, int depth, int[] size) {
		if (hat.getArity() < 1 || hat.getArity() > 2) throw new Unavailable();
		Term context = hat.getRootSymbol().getSimpleContext();
		inspect(context, depth + 1, size);
		if (context.containsHatSubterm() ||
				!context.getVariables().equals(java.util.Set.of(hat.getRootSymbol().getVariable())))
			throw new Unavailable();
		inspect(hat.getArgument(), depth + 1, size);
	}

	/**
	 * Substitutes n+offset (or the constant offset) for every formal parameter.
	 * Two-parameter powers are restricted to their common-index diagonal.
	 * Constant context powers are expanded; equal adjacent powers are merged.
	 * All exponent arithmetic is checked.
	 *
	 * @param term the symbolic term
	 * @param fixed whether the new parameter is constant
	 * @param offset the nonnegative parameter value or shift
	 * @return the normalized transformed term
	 * @throws Unavailable if unsupported or beyond the bounds
	 * @throws ArithmeticException on exponent overflow
	 */
	static Term reindex(Term term, boolean fixed, int offset) {
		return reindex(term, fixed ? 0 : 1, offset);
	}

	/**
	 * Assigns multiplier*n+offset to every formal parameter. This selects the
	 * diagonal of two-parameter patterns; it does not identify their full sets
	 * of independently indexed instances. Adjacent context powers are normalized.
	 *
	 * @param term the symbolic term with at most two parameters per power
	 * @param multiplier the nonnegative coefficient of the common parameter
	 * @param offset the nonnegative additive shift
	 * @return the normalized unary term representing the selected diagonal
	 * @throws Unavailable if a coefficient is negative or structural bounds fail
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	static Term reindex(Term term, int multiplier, int offset) {
		if (multiplier < 0 || offset < 0) throw new Unavailable();
		check(term);
		Term result = transform(term, multiplier, offset);
		check(result);
		return result;
	}

	/**
	 * Transforms a previously bounded term recursively.
	 *
	 * @param term the current subterm
	 * @param multiplier the coefficient of the common parameter
	 * @param offset the nonnegative parameter value or shift
	 * @return the transformed subterm
	 */
	private static Term transform(Term term, int multiplier, int offset) {
		if (term instanceof Variable) return term;
		if (term instanceof HatFunction hat) {
			int a = Math.multiplyExact(multiplier, hat.getA());
			int b = Math.addExact(hat.getB(), Math.multiplyExact(hat.getA(), offset));
			return power(hat.getRootSymbol(), transform(hat.getArgument(), multiplier, offset), a, b);
		}
		List<Term> arguments = new ArrayList<>();
		for (int i = 0; i < term.getRootSymbol().getArity(); i++)
			arguments.add(transform(term.get(i), multiplier, offset));
		return fold(new Function(term.getRootSymbol(), arguments));
	}

	/**
	 * Absorbs one ordinary context surrounding a power of that same context.
	 * This turns c(c^(a*n+b)(u)) into c^(a*n+b+1)(u).
	 *
	 * @param function the rebuilt ordinary function
	 * @return the folded power, or the unchanged function
	 * @throws ArithmeticException on exponent overflow
	 */
	private static Term fold(Function function) {
		check(function);
		for (Term candidate : function.getHatSubterms()) {
			if (!(candidate instanceof HatFunction hat)) continue;
			HatFunctionSymbol symbol = hat.getRootSymbol();
			Substitution match = new Substitution();
			if (symbol.getSimpleContext().isMoreGeneralThan(function, match) &&
					match.get(symbol.getVariable()) instanceof HatFunction inner && inner.getRootSymbol() == symbol)
				return power(symbol, inner.getArgument(), inner.getA(), Math.addExact(inner.getB(), 1));
		}
		return function;
	}

	/**
	 * Builds a normalized context power with checked exponent arithmetic.
	 *
	 * @param symbol the ground context symbol
	 * @param argument the transformed argument
	 * @param a the parameter coefficient
	 * @param b the constant exponent
	 * @return the normalized power
	 * @throws Unavailable if expansion exceeds the bounds
	 * @throws ArithmeticException on exponent overflow
	 */
	private static Term power(HatFunctionSymbol symbol, Term argument, int a, int b) {
		if (a == 0) return expand(symbol, argument, b);
		if (argument instanceof HatFunction inner && inner.getRootSymbol() == symbol)
			return power(symbol, inner.getArgument(), Math.addExact(a, inner.getA()),
					Math.addExact(b, inner.getB()));
		Substitution match = new Substitution();
		if (argument instanceof Function && symbol.getSimpleContext().isMoreGeneralThan(argument, match))
			return power(symbol, match.get(symbol.getVariable()), a, Math.addExact(b, 1));
		return new HatFunction(symbol, argument, a, b);
	}

	/**
	 * Expands a constant context power with intermediate resource checks.
	 *
	 * @param symbol the ground context symbol
	 * @param argument the term placed in the hole
	 * @param count the number of context applications
	 * @return the expanded term
	 * @throws Unavailable if expansion exceeds the bounds
	 */
	private static Term expand(HatFunctionSymbol symbol, Term argument, int count) {
		if (count > MAX_SIZE) throw new Unavailable();
		Term result = argument;
		for (int i = 0; i < count; i++) {
			result = insert(symbol.getSimpleContext(), result);
			check(result);
		}
		return result;
	}

	/**
	 * Fills a checked ground context without automatically folding its outer layer
	 * back into a context power, as ordinary term substitution would do.
	 *
	 * @param context the bounded ordinary context, whose only variable is its hole
	 * @param argument the term placed at every occurrence of that hole
	 * @return the explicit context application, preserving argument identities
	 */
	private static Term insert(Term context, Term argument) {
		if (context instanceof Variable) return argument;
		List<Term> children = new ArrayList<>();
		for (int i = 0; i < context.getRootSymbol().getArity(); i++)
			children.add(insert(context.get(i), argument));
		return new Function(context.getRootSymbol(), children);
	}

	/**
	 * Matches a symbolic rule at a fixed position through ordinary functions.
	 * No position is interpreted as entering a formal context power.
	 *
	 * @param current the current symbolic term
	 * @param left the fresh symbolic rule's left side
	 * @param right the corresponding right side
	 * @param position the enclosing ordinary position
	 * @return the symbolic successor
	 * @throws Unavailable if the match fails or the result exceeds the bounds
	 */
	static Term rewrite(Term current, Term left, Term right, Position position) {
		Term redex = current;
		for (Integer child : position) {
			if (!(redex instanceof Function) || child < 0 || child >= redex.getRootSymbol().getArity())
				throw new Unavailable();
			redex = redex.get(child);
		}
		Substitution match = new Substitution();
		if (!match(left, redex, match) || !left.getVariables().containsAll(right.getVariables()))
			throw new Unavailable();
		Term result = current.replace(position, substitute(right, match));
		return reindex(result, false, 0);
	}

	/**
	 * Matches normalized unary context powers for every nonnegative common index.
	 * Residual substitutions may themselves contain powers of that index. A single
	 * matcher preserves all sharing, including repeated occurrences of a variable.
	 *
	 * @param pattern the fresh normalized rule subterm
	 * @param target the normalized subject subterm
	 * @param matcher the accumulated residual-variable bindings, extended in place
	 * @return true if the match holds identically for every common index
	 * @throws Unavailable if a constructed residual term exceeds the bounds
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static boolean match(Term pattern, Term target, Substitution matcher) {
		if (pattern instanceof Variable variable) {
			Term previous = matcher.get(variable);
			return previous == null ? matcher.add(variable, target) : previous.deepEquals(target);
		}
		if (pattern instanceof HatFunction hat) return matchPower(hat, target, matcher);
		return matchFunction(pattern, target, matcher);
	}

	/**
	 * Matches ordinary structure, exposing one guaranteed context layer when
	 * the subject is a power with a positive constant exponent. Thus s(X) can
	 * match s^(n+1)(u), whereas matching s^n(u) is refused at index zero.
	 *
	 * @param pattern the ordinary rule subterm
	 * @param target the subject subterm, possibly a context power
	 * @param matcher the accumulated variable bindings
	 * @return true if the ordinary structure and every child match for all indices
	 * @throws Unavailable if exposing the context exceeds the bounds
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static boolean matchFunction(Term pattern, Term target, Substitution matcher) {
		if (target instanceof HatFunction hat) {
			if (hat.getB() < 1 || !(hat.getRootSymbol().getSimpleContext() instanceof Function)) return false;
			Term residual = power(hat.getRootSymbol(), hat.getArgument(), hat.getA(), hat.getB() - 1);
			target = expand(hat.getRootSymbol(), residual, 1);
		}
		if (!(pattern instanceof Function function) || !(target instanceof Function subject) ||
				function.getRootSymbol() != subject.getRootSymbol()) return false;
		for (int i = 0; i < function.getRootSymbol().getArity(); i++)
			if (!match(function.getChild(i), subject.getChild(i), matcher)) return false;
		return true;
	}

	/**
	 * Cancels equal contexts using coefficientwise nonnegative exponent subtraction.
	 * For example c^(n+1)(X) matches c^(2*n+1)(u) with X=c^n(u).
	 * A negative difference is rejected even if a few ground instances would match.
	 *
	 * @param pattern the fresh normalized unary power
	 * @param target the subject subterm
	 * @param matcher the accumulated variable bindings
	 * @return true if the residual arguments match for every nonnegative index
	 * @throws Unavailable if the residual term exceeds the bounds
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static boolean matchPower(HatFunction pattern, Term target, Substitution matcher) {
		if (!(target instanceof HatFunction subject) || pattern.getRootSymbol() != subject.getRootSymbol())
			return false;
		int a = Math.subtractExact(subject.getA(), pattern.getA());
		int b = Math.subtractExact(subject.getB(), pattern.getB());
		return a >= 0 && b >= 0 && match(pattern.getArgument(),
				power(subject.getRootSymbol(), subject.getArgument(), a, b), matcher);
	}

	/**
	 * Applies a matcher with checked context-power addition instead of ordinary
	 * hat substitution's integer arithmetic.
	 *
	 * @param term the fresh symbolic right side
	 * @param match its variable matcher
	 * @return the normalized instance
	 * @throws ArithmeticException on exponent overflow
	 */
	private static Term substitute(Term term, Substitution match) {
		if (term instanceof Variable variable) return match.getOrDefault(variable, variable);
		if (term instanceof HatFunction hat)
			return power(hat.getRootSymbol(), substitute(hat.getArgument(), match), hat.getA(), hat.getB());
		List<Term> arguments = new ArrayList<>();
		for (int i = 0; i < term.getRootSymbol().getArity(); i++)
			arguments.add(substitute(term.get(i), match));
		return fold(new Function(term.getRootSymbol(), arguments));
	}

	/**
	 * Local bounded-check failure, caught only by the witness extractor.
	 *
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	static final class Unavailable extends RuntimeException {
		/** Serialization version of this local failure signal. */
		@Serial
		private static final long serialVersionUID = 1L;

		/** Builds a cheap local control-flow signal. */
		Unavailable() { super(null, null, false, false); }
	}
}
