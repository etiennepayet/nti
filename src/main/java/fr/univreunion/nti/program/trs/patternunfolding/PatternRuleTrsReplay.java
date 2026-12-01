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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.witness.OriginalTrsRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * A checked finite instance of a pattern derivation, not a JSON nontermination
 * witness. Endpoint equality is checked after instantiation and grounding.
 * Success at one parameter value does not establish validity at other values.
 *
 * @param source the instantiated ground left side
 * @param target the instantiated ground right side reached by replay
 * @param actions the precise actions in original-input numbering
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public record PatternRuleTrsReplay(Term source, Term target, List<WitnessAction> actions) {
	/** Maximum parameter for this diagnostic finite replay. */
	private static final int MAX_PARAMETER = 64;
	/** Maximum expanded term size during instantiation and replay. */
	private static final int MAX_SIZE = 4_096;
	/** Maximum term depth during instantiation and replay. */
	private static final int MAX_DEPTH = 64;

	/**
	 * Copies the action list of a checked finite derivation.
	 *
	 * @param source the ground source
	 * @param target the ground target
	 * @param actions the original-rule actions
	 */
	public PatternRuleTrsReplay {
		actions = List.copyOf(actions);
	}

	/**
	 * Instantiates a unary pattern or the common-index diagonal of a two-parameter
	 * pattern and replays its retained original-rule trace.
	 * All remaining variables are replaced by the same supplied ground term.
	 * Unsupported histories, patterns with more than two parameters, generalized rules, failed
	 * matches, unequal endpoints, interruptions or exceeded bounds return empty.
	 * The parameter is bounded to 64, traces to 4096 steps, history depth to 128,
	 * and intermediate terms to depth 64 and 4096 expanded nodes.
	 *
	 * @param pattern the pattern rule to check
	 * @param original the original input TRS used for numbering
	 * @param index the nonnegative parameter value
	 * @param grounding the common ground image for residual variables
	 * @return the checked finite derivation, or empty if unavailable
	 * @throws IllegalArgumentException if the index is negative, the grounding
	 * term is not ground, or a used rule is absent from the original input
	 */
	public static Optional<PatternRuleTrsReplay> at(PatternRuleTrs pattern, Trs original,
			int index, Term grounding) {
		if (index < 0) throw new IllegalArgumentException("Negative pattern index");
		if (grounding == null || !grounding.isGround())
			throw new IllegalArgumentException("Replay requires a ground image for variables");
		if (index > MAX_PARAMETER || pattern.getLeft().getArity() > 2 ||
				pattern.getRight() == null || pattern.getRight().getArity() > 2 || oversized(grounding) ||
				!boundedPattern(pattern))
			return Optional.empty();
		Optional<List<PatternRuleTrsProvenance.Step>> trace = pattern.getProvenance().stepsAt(index);
		if (trace.isEmpty()) return Optional.empty();
		PatternRuleTrs copy = pattern.deepCopy();
		Term source = instantiate(copy.getLeft(), index, grounding);
		Term target = instantiate(copy.getRight(), index, grounding);
		if (source == null || target == null) return Optional.empty();
		return replay(source, target, trace.orElseThrow(), original);
	}

	/**
	 * Checks both symbolic sides and stored substitutions before deep copying.
	 *
	 * @param pattern the candidate pattern with two non-null sides
	 * @return true if the representation fits the supported structural bounds
	 */
	private static boolean boundedPattern(PatternRuleTrs pattern) {
		try {
			PatternWitnessTerms.checkPattern(pattern.getLeft());
			PatternWitnessTerms.checkPattern(pattern.getRight());
			return true;
		} catch (PatternWitnessTerms.Unavailable | ArithmeticException unavailable) {
			return false;
		}
	}

	/**
	 * Replays on fresh rule copies and checks exact equality with the right side.
	 *
	 * @param source the ground left instance
	 * @param target the ground right instance
	 * @param trace the proposed steps
	 * @param original the original input
	 * @return the checked derivation or empty
	 * @throws IllegalArgumentException if a used rule is absent from the input
	 */
	private static Optional<PatternRuleTrsReplay> replay(Term source, Term target,
			List<PatternRuleTrsProvenance.Step> trace, Trs original) {
		Term current = source;
		List<WitnessAction> actions = new ArrayList<>();
		for (PatternRuleTrsProvenance.Step step : trace) {
			if (Thread.currentThread().isInterrupted() || step.rule().isGeneralized()) return Optional.empty();
			int number = OriginalTrsRules.numberOf(original, step.rule());
			RuleTrs rule = step.rule().deepCopy();
			Term redex = current.get(step.position());
			Substitution match = new Substitution();
			if (redex == null || !rule.getLeft().isMoreGeneralThan(redex, match)) return Optional.empty();
			current = current.replace(step.position(), rule.getRight().apply(match));
			if (oversized(current)) return Optional.empty();
			actions.add(WitnessAction.at(number, step.position()));
		}
		return current.deepEquals(target) ? Optional.of(new PatternRuleTrsReplay(source, current, actions)) :
				Optional.empty();
	}

	/**
	 * Instantiates all formal parameters at the common index with intermediate
	 * size checks before grounding residual variables. This uses the symbolic
	 * upsilon representation rather than applying only the first pumping substitution.
	 *
	 * @param pattern the private pattern copy
	 * @param index the parameter value
	 * @param grounding the residual variable image
	 * @return the ground instance, or null if bounds are exceeded
	 */
	private static Term instantiate(SimplePatternTerm pattern, int index, Term grounding) {
		try {
			PatternWitnessTerms.checkPattern(pattern);
			Term term = PatternWitnessTerms.reindex(pattern.getUpsilon(), true, index);
			term = term.replaceVariables(grounding);
			return oversized(term) ? null : term;
		} catch (PatternWitnessTerms.Unavailable | ArithmeticException unavailable) {
			return null;
		}
	}

	/**
	 * Checks depth and expanded size without recursive traversal.
	 *
	 * @param term the term to inspect
	 * @return true on interruption or exceeded bounds
	 */
	private static boolean oversized(Term term) {
		ArrayDeque<TermDepth> pending = new ArrayDeque<>();
		pending.add(new TermDepth(term, 0));
		int size = 0;
		while (!pending.isEmpty()) {
			TermDepth entry = pending.removeLast();
			if (++size > MAX_SIZE || entry.depth() > MAX_DEPTH || Thread.currentThread().isInterrupted()) return true;
			if (entry.term().isVariable()) continue;
			for (int i = 0; i < entry.term().getRootSymbol().getArity(); i++)
				pending.add(new TermDepth(entry.term().get(i), entry.depth() + 1));
		}
		return false;
	}

	/**
	 * Entry for iterative term inspection.
	 *
	 * @param term the inspected subterm
	 * @param depth its depth from the root
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record TermDepth(Term term, int depth) {}
}
