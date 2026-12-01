/*
 * Copyright 2025 Etienne Payet <etienne.payet at univ-reunion.fr>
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

import java.util.HashMap;
import java.util.Map;

import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;
import fr.univreunion.nti.term.pattern.PatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;

/**
 * An intermediate structure used for applying the operator T^{\pi}_{P,B} of
 * E. Payet,
 * <a href="https://doi.org/10.1017/S1471068425100100"><i>Non-Termination of
 * Logic Programs Using Patterns</i></a>, Theory and Practice of Logic
 * Programming 25(4), pp. 739--755, 2025.
 * <p>
 * It is used in the method RuleLp.unfoldPattern(...).
 * 
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */

public final class PatternRuleLpInProgress {

	/**
	 * The pattern substitution computed so far
	 * during the unfolding.
	 */
	private final PatternSubstitution patternSubstitution;
	
	/**
	 * The iteration of the unfolding operator at
	 * which this rule in progress is generated.
	 */
	private final int iteration;

	/** Original clause and complete fact resolutions, or null if unavailable. */
	private final PatternRuleLpHistory history;
	/** Number of consecutive prefix atoms already resolved. */
	private final int resolvedPrefix;
	/** Symbolic construction of this prefix, or unavailable. */
	private final PatternRuleLpDerivation derivation;
		
	/**
	 * Builds a pattern rule in progress from
	 * the provided elements.
	 * 
	 * @param patternSubstitution the pattern substitution
	 * computed so far during the unfolding
	 * @param iteration the iteration of the
	 * unfolding operator at which this rule
	 * in progress is generated
	 * @throws IllegalArgumentException if the
	 * given iteration is negative
	 */
	public PatternRuleLpInProgress(
			PatternSubstitution patternSubstitution,
			int iteration) {
		
		this(patternSubstitution, iteration, null, 0, null);
	}

	/**
	 * Builds a prefix carrying both finite and symbolic provenance.
	 *
	 * @param patternSubstitution the accumulated substitution
	 * @param iteration the generation iteration
	 * @param history the original derivation, or null if unavailable
	 * @param resolvedPrefix the number of resolved prefix atoms
	 * @param derivation the symbolic construction recipe, or null if unavailable
	 * @throws IllegalArgumentException if the iteration is negative
	 */
	PatternRuleLpInProgress(PatternSubstitution patternSubstitution, int iteration,
			PatternRuleLpHistory history, int resolvedPrefix, PatternRuleLpDerivation derivation) {
		if (iteration < 0)
			throw new IllegalArgumentException(
					"construction of a LP pattern rule in progress with a negative iteration");
		
		this.patternSubstitution = patternSubstitution;
		this.iteration = iteration;
		this.history = history;
		this.resolvedPrefix = resolvedPrefix;
		this.derivation = derivation;
	}
	
	/**
	 * Builds an empty pattern rule in progress
	 * from the provided elements.
	 * 
	 * @param iteration the iteration of the
	 * unfolding operator at which this rule
	 * in progress is generated
	 * @throws IllegalArgumentException if the
	 * given iteration is negative
	 */
	public PatternRuleLpInProgress(int iteration) {
		this(SimplePatternSubstitution.empty(), iteration);
	}
	
	/**
	 * Starts unfolding an original clause before any prefix resolution.
	 *
	 * @param source the clause being unfolded
	 * @return the initial rule in progress
	 */
	static PatternRuleLpInProgress fromOriginal(RuleLp source) {
		return new PatternRuleLpInProgress(SimplePatternSubstitution.empty(), 0,
				PatternRuleLpHistory.start(source), 0, PatternRuleLpDerivation.start(source));
	}

	/**
	 * Records the resolution of the next prefix atom with a tracked fact.
	 *
	 * @param substitution the resulting substitution
	 * @param fact the fact used for resolution
	 * @param bodyIndex the resolved body position
	 * @param iteration the resulting generation iteration
	 * @return the next intermediate rule, with unavailable provenance if unsupported
	 */
	PatternRuleLpInProgress afterFact(PatternSubstitution substitution,
			PatternRuleLp fact, int bodyIndex, int iteration) {
		return afterFact(substitution, fact, bodyIndex, iteration, -1);
	}

	/**
	 * Records the exact choice among the independently reproducible unifiers.
	 *
	 * @param substitution the resulting substitution
	 * @param fact the fact used for resolution
	 * @param bodyIndex the zero-based resolved body position
	 * @param iteration the resulting generation iteration
	 * @param choice the zero-based position in the ordered unifier collection,
	 * or a negative value if the choice is unavailable
	 * @return the next intermediate rule, retaining finite and symbolic
	 * provenance when each is supported
	 * @throws IllegalArgumentException if the iteration is negative
	 */
	PatternRuleLpInProgress afterFact(PatternSubstitution substitution,
			PatternRuleLp fact, int bodyIndex, int iteration, int choice) {
		PatternRuleLpHistory next = null;
		if (bodyIndex == this.resolvedPrefix)
			next = PatternRuleLpHistory.afterFact(this.history, fact);
		return new PatternRuleLpInProgress(substitution, iteration, next, bodyIndex + 1,
				bodyIndex == this.resolvedPrefix ? PatternRuleLpDerivation.resolveFact(
						this.derivation, fact.derivation(), bodyIndex, choice) : null);
	}

	/**
	 * Retains the next unresolved atom and marks the remaining suffix.
	 *
	 * @param bodyIndex the selected body position
	 * @param bodyLength the source clause body length
	 * @return the projected history, or null for a skipped prefix or invalid position
	 */
	PatternRuleLpHistory project(int bodyIndex, int bodyLength) {
		if (bodyIndex != this.resolvedPrefix || bodyIndex < 0 || bodyIndex >= bodyLength)
			return null;
		return PatternRuleLpHistory.project(this.history, bodyLength - bodyIndex - 1);
	}

	/**
	 * Returns the immutable original derivation.
	 *
	 * @return the history, or null if unavailable
	 */
	PatternRuleLpHistory history() { return this.history; }

	/**
	 * Returns the number of resolved prefix atoms.
	 *
	 * @return the resolved prefix length
	 */
	int resolvedPrefix() { return this.resolvedPrefix; }

	/**
	 * Returns the symbolic prefix construction.
	 *
	 * @return the symbolic construction recipe, or null if unavailable
	 */
	PatternRuleLpDerivation derivation() { return this.derivation; }

	/**
	 * Returns a deep copy of this rule in progress
	 * i.e., a copy where each subterm is also copied,
	 * even variable subterms.
	 * <p>
	 * The returned copy is "flattened" i.e., each of
	 * its subterms is the only element of its class
	 * and is its own schema.
	 * 
	 * @return a deep copy of this rule in progress
	 */
	public PatternRuleLpInProgress deepCopy() {
		return PatternRuleLpInProgressCopier.deepCopy(this);
	}
	
	/**
	 * Returns a deep copy of this rule in progress
	 * i.e., a copy where each subterm is also copied,
	 * even variable subterms.
	 * <p>
	 * The specified map is used to store subterm
	 * copies and is constructed incrementally.
	 * <p>
	 * The returned copy is "flattened" i.e., each of
	 * its subterms is the only element of its class
	 * and is its own schema.
	 * 
	 * @param copies a set of pairs <code>(s,t)</code>
	 * where the term <code>t</code> is a deep copy of
	 * <code>s</code>
	 * @return a deep copy of this rule in progress
	 */
	public PatternRuleLpInProgress deepCopy(Map<Term, Term> copies) {
		return PatternRuleLpInProgressCopier.deepCopy(this, copies);
	}
	
	/**
	 * Returns the pattern substitution of
	 * this rule in progress.
	 * 
	 * @return the pattern substitution of
	 * this rule in progress
	 */
	public PatternSubstitution getPatternSubstitution() {
		return this.patternSubstitution;
	}
	
	/**
	 * Returns the iteration of the unfolding operator
	 * at which this rule in progress is generated.
	 * 
	 * @return the iteration of the unfolding operator
	 * at which this rule in progress is generated
	 */
	public int getIteration() {
		return this.iteration;
	}
	
	/**
	 * Returns a string representation of this
	 * object relatively to the given set
	 * of variable symbols.
	 * 
	 * @param variables a set of pairs <code>(V,s)</code>
	 * where <code>s</code> is the string associated to
	 * variable <code>V</code>
	 * @return a string representation using the supplied variable symbols
	 */
	public String toString(Map<Variable,String> variables) {
		return PatternRuleLpInProgressFormatter.format(this, variables);
	}
	
	/**
	 * Returns a string representation of this object.
	 *
	 * @return a string representation with automatically assigned variable symbols
	 */
	@Override
	public String toString() {
		return this.toString(new HashMap<>());
	}
}
