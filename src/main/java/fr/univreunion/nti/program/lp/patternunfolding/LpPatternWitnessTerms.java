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

import java.io.Serial;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;

import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.HatFunction;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.PatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Structural bounds checked before copying or analyzing symbolic LP evidence.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class LpPatternWitnessTerms {

	/** Root position used to follow term bindings before inspecting their structure. */
	private static final Position ROOT = new Position();
	/** Prevents instantiation of this utility class. */
	private LpPatternWitnessTerms() {}

	/**
	 * Checks several terms under a shared 4096-node budget and depth limit of 64.
	 *
	 * @param terms the terms to inspect, counting shared subterms at each occurrence
	 * @throws Unavailable if a term is null, unsupported or too large, or checking
	 * is interrupted
	 */
	static void checkAll(List<? extends Term> terms) {
		int[] nodes = {0};
		for (Term term : terms) check(term, 0, nodes);
	}

	/**
	 * Checks a pattern with at most two parameters, including its base term,
	 * expanded term and substitution.
	 *
	 * @param pattern the pattern to inspect
	 * @throws Unavailable if the pattern is null, unsupported or exceeds the
	 * structural bounds, or checking is interrupted
	 */
	static void checkPattern(SimplePatternTerm pattern) {
		if (pattern == null || pattern.getArity() > 2) throw new Unavailable();
		checkAll(List.of(pattern.getBaseTerm(), pattern.getUpsilon()));
		checkSubstitution(pattern.getPatternSubstitution());
	}

	/**
	 * Checks a substitution with at most two parameters and a shared node budget
	 * for all keys and values.
	 *
	 * @param substitution the accumulated pattern substitution
	 * @throws Unavailable if the substitution is null, unsupported or exceeds
	 * the structural bounds, or checking is interrupted
	 */
	static void checkSubstitution(PatternSubstitution substitution) {
		if (substitution == null || substitution.getArity() > 2) throw new Unavailable();
		int[] nodes = {0};
		for (Substitution component : substitution)
			for (var entry : component) {
				check(entry.getKey(), 0, nodes);
				check(entry.getValue(), 0, nodes);
			}
	}

	/**
	 * Checks a bound term recursively, admitting ordinary functions, variables
	 * and bounded context powers with at most two parameters and no variables
	 * outside the context hole.
	 *
	 * @param term the term whose root binding is followed before inspection
	 * @param depth the current depth, with zero denoting a top-level term
	 * @param nodes a one-element array containing the shared node count, updated in place
	 * @throws Unavailable if the term is null, unsupported or exceeds the bounds,
	 * or checking is interrupted
	 */
	private static void check(Term term, int depth, int[] nodes) {
		if (term == null || depth > 64 || ++nodes[0] > 4096 || Thread.currentThread().isInterrupted())
			throw new Unavailable();
		term = term.get(ROOT);
		if (term instanceof Variable) return;
		if (term instanceof HatFunction hat) {
			if (hat.getArity() > 2 || hat.getA() < 0 || hat.getB() < 0 || hat.getA() > 4096 || hat.getB() > 4096)
				throw new Unavailable();
			Term context = hat.getRootSymbol().getSimpleContext();
			check(context, depth + 1, nodes);
			if (context.containsHatSubterm() || !context.getVariables().equals(Set.of(hat.getRootSymbol().getVariable())))
				throw new Unavailable();
			check(hat.getArgument(), depth + 1, nodes);
			return;
		}
		if (!(term instanceof Function function)) throw new Unavailable();
		for (int i = 0; i < function.getRootSymbol().getArity(); i++)
			check(function.getChild(i), depth + 1, nodes);
	}

	/**
	 * Selects the common-index diagonal of a bounded private pattern side.
	 * All formal parameters receive the same value. Base terms and residual
	 * variables keep their identities, including sharing with the other side.
	 * This operation restricts the represented family; it does not certify chaining.
	 *
	 * @param side the private side to restrict
	 * @return the unary diagonal, or null if the simple-pattern factory rejects it
	 * @throws Unavailable if structural bounds fail or checking is interrupted
	 * @throws ArithmeticException if summing exponent coefficients overflows
	 */
	static SimplePatternTerm diagonal(SimplePatternTerm side) {
		checkPattern(side);
		Substitution substitution = new Substitution();
		for (var entry : side.getPatternSubstitution().getHatFunctionSubstitution())
			substitution.add(entry.getKey(), diagonalTerm(entry.getValue()));
		SimplePatternSubstitution simple = SimplePatternSubstitution.tryBuildTakingOwnership(substitution);
		SimplePatternTerm result = simple == null ? null : SimplePatternTerm.tryBuild(side.getBaseTerm(), simple);
		if (result != null) checkPattern(result);
		return result;
	}

	/**
	 * Replaces each exponent vector in a previously bounded term by its sum,
	 * retaining its constant coefficient and the identities of residual variables.
	 *
	 * @param term the bounded substitution image or one of its subterms
	 * @return the corresponding unary symbolic term
	 * @throws Unavailable if extraction is interrupted
	 * @throws ArithmeticException if summing exponent coefficients overflows
	 */
	private static Term diagonalTerm(Term term) {
		if (Thread.currentThread().isInterrupted()) throw new Unavailable();
		term = term.get(ROOT);
		if (term instanceof Variable) return term;
		if (term instanceof HatFunction hat)
			return new HatFunction(hat.getRootSymbol(), diagonalTerm(hat.getArgument()), hat.getA(), hat.getB());
		List<Term> arguments = new ArrayList<>();
		for (int i = 0; i < term.getRootSymbol().getArity(); i++) arguments.add(diagonalTerm(term.get(i)));
		return new Function(term.getRootSymbol(), arguments);
	}

	/**
	 * Local failure, caught at the exporter boundary without changing the proof.
	 *
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	static final class Unavailable extends RuntimeException {
		/** Serialization version of this internal failure signal. */
		@Serial private static final long serialVersionUID = 1L;
		/** Builds a failure signal without a message, suppression or stack trace. */
		Unavailable() { super(null, null, false, false); }
	}
}
