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

import java.util.ArrayList;
import java.util.List;
import java.util.Objects;
import java.util.Optional;

import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.term.Position;

/**
 * Immutable construction history of a TRS pattern rule. Original rule objects
 * retain their identity across TRS copies, pattern copies and variable renamings.
 * Leaves resolve the source identity retained by {@link RuleTrs#getOriginalRule()}.
 * Replay still checks their steps against the original input. This is
 * preparation for witness export, not an infinite-derivation certificate.
 * Proposition 9 refers to the Payet WST 2025 paper cited by {@link PatternRuleTrs}.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class PatternRuleTrsProvenance {
	/**
	 * Supported construction nodes and explicit unavailable leaves.
	 *
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	enum Kind {
		/** One original rewrite rule. */
		ORIGINAL,
		/** Nested pumping followed by a closing rule. */
		PROPOSITION_9,
		/** A context shift followed by its enclosing closure. */
		CONTEXT_SHIFT,
		/** Two synchronized context shifts followed by their closure. */
		TWO_CONTEXT_SHIFTS,
		/** Composition at an ordinary base-term position. */
		UNFOLD,
		/** Finite instantiation of a parent history. */
		FIXED,
		/** Unary additive reindexing of a parent history. */
		SHIFTED,
		/** Two-parameter weakening, restricted to the common-index diagonal. */
		SPLIT,
		/** A construction without supported original-rule provenance. */
		UNAVAILABLE
	}

	/** Bounds on finite trace materialization, independent of proof search. */
	private static final int MAX_STEPS = 4_096;
	/** Maximum parent nesting accepted during trace reconstruction. */
	private static final int MAX_DEPTH = 128;

	/** Construction operation represented by this node. */
	private final Kind kind;
	/** Original leaf rules in execution order. */
	private final List<RuleTrs> rules;
	/** Immutable parent histories, in composition order. */
	private final List<PatternRuleTrsProvenance> parents;
	/** Selected macro occurrence or relative unfolding position. */
	private final Position position;
	/** Fixed parameter or additive shift, depending on the operation. */
	private final int index;
	/** Explanation of unsupported ancestry or exceeded depth, or null. */
	private final String reason;
	/** Maximum parent nesting below this node. */
	private final int height;

	/**
	 * Builds an immutable history node.
	 *
	 * @param kind the construction kind
	 * @param rules the original rules used by a leaf
	 * @param parents the source histories
	 * @param position the selected subterm position
	 * @param index the fixed index or offset
	 * @param reason the explanation for an unavailable history
	 */
	private PatternRuleTrsProvenance(Kind kind, List<RuleTrs> rules,
			List<PatternRuleTrsProvenance> parents, Position position, int index, String reason) {
		this.kind = kind;
		this.rules = List.copyOf(rules);
		this.parents = List.copyOf(parents);
		this.position = Objects.requireNonNull(position);
		this.index = index;
		this.height = parents.stream().mapToInt(parent -> parent.height + 1).max().orElse(0);
		if (this.height > MAX_DEPTH)
			this.reason = "Provenance depth limit exceeded";
		else if (reason != null)
			this.reason = reason;
		else
			this.reason = parents.stream().map(parent -> parent.reason)
					.filter(Objects::nonNull).findFirst().orElse(null);
	}

	/**
	 * Records the lift of one TRS rule using its retained source identity.
	 * This also handles rules from the working TRS copies used by DP processors.
	 *
	 * @param rule the original rule or a copy retaining its source identity
	 * @return its history
	 */
	public static PatternRuleTrsProvenance original(RuleTrs rule) {
		return new PatternRuleTrsProvenance(Kind.ORIGINAL, List.of(rule.getOriginalRule()),
				List.of(), new Position(), 0, null);
	}

	/**
	 * Records Proposition 9: n applications of the first rule at successively
	 * nested occurrences, followed by the closing rule at the final occurrence.
	 * Both rules are resolved to their retained source identities before recording.
	 *
	 * @param first the pumping rule or a copy retaining its source identity
	 * @param closing the closing rule or a copy retaining its source identity
	 * @param position the chosen occurrence in the first rule's right side
	 * @return the parametric history
	 */
	public static PatternRuleTrsProvenance proposition9(RuleTrs first, RuleTrs closing, Position position) {
		return new PatternRuleTrsProvenance(Kind.PROPOSITION_9,
				List.of(first.getOriginalRule(), closing.getOriginalRule()), List.of(), position, 0, null);
	}

	/**
	 * Records n applications of a context-shift rule at the same position,
	 * followed by the closing rule at the root of the enclosing context.
	 * Both rules retain their input identities across working TRS copies.
	 *
	 * @param shifting the shifting rule or a copy retaining its source identity
	 * @param closing the closing rule or a copy retaining its source identity
	 * @param position the shifted occurrence in the closing rule's left side
	 * @return the parametric history, still requiring replay
	 */
	public static PatternRuleTrsProvenance contextShift(RuleTrs shifting, RuleTrs closing, Position position) {
		return new PatternRuleTrsProvenance(Kind.CONTEXT_SHIFT,
				List.of(shifting.getOriginalRule(), closing.getOriginalRule()), List.of(), position, 0, null);
	}

	/**
	 * Records n root steps reducing the first argument, then n root steps
	 * reducing the second argument, followed by one root closing step.
	 * The two reductions share the same parameter. All three source identities
	 * are retained across working TRS copies; the history still requires replay.
	 *
	 * @param first the rule reducing the first argument
	 * @param second the rule reducing the second argument
	 * @param closing the closing rule
	 * @return the parametric history
	 */
	public static PatternRuleTrsProvenance twoContextShifts(RuleTrs first, RuleTrs second, RuleTrs closing) {
		return new PatternRuleTrsProvenance(Kind.TWO_CONTEXT_SHIFTS,
				List.of(first.getOriginalRule(), second.getOriginalRule(), closing.getOriginalRule()),
				List.of(), new Position(), 0, null);
	}

	/**
	 * Records composition with a second derivation below a base-term position.
	 * Pattern substitutions remain in the resulting rule; finite replay checks
	 * that this action sequence realizes the instantiated, specialized endpoints.
	 *
	 * @param source the source history
	 * @param unfolding the history used for unfolding
	 * @param position the unfolding position in the source right side
	 * @return the composite history, retaining unsupported parents too
	 */
	public static PatternRuleTrsProvenance unfold(PatternRuleTrsProvenance source,
			PatternRuleTrsProvenance unfolding, Position position) {
		return new PatternRuleTrsProvenance(Kind.UNFOLD, List.of(), List.of(source, unfolding), position, 0, null);
	}

	/**
	 * Records finite-instantiation weakening, independent of subsequent indexes.
	 *
	 * @param source the original history
	 * @param index the fixed nonnegative index
	 * @return the weakened history
	 * @throws IllegalArgumentException if the index is negative
	 */
	public static PatternRuleTrsProvenance fixed(PatternRuleTrsProvenance source, int index) {
		return reindex(Kind.FIXED, source, index);
	}

	/**
	 * Records unary hat weakening, mapping n to n+offset.
	 *
	 * @param source the original history
	 * @param offset the nonnegative index shift
	 * @return the weakened history
	 * @throws IllegalArgumentException if the offset is negative
	 */
	public static PatternRuleTrsProvenance shifted(PatternRuleTrsProvenance source, int offset) {
		return reindex(Kind.SHIFTED, source, offset);
	}

	/**
	 * Records two-parameter weakening on the diagonal: both new parameters
	 * take the same value n, so the source parameter becomes 2*n+offset.
	 * Symbolic replay must still verify the specialized endpoints after composition.
	 *
	 * @param source the unary source history
	 * @param offset the nonnegative weakening index
	 * @return the transformed history, preserving unavailable ancestry
	 * @throws IllegalArgumentException if the offset is negative
	 */
	public static PatternRuleTrsProvenance split(PatternRuleTrsProvenance source, int offset) {
		return reindex(Kind.SPLIT, source, offset);
	}

	/**
	 * Builds one index transformation.
	 *
	 * @param kind the transformation kind
	 * @param source the source history
	 * @param index the fixed index or offset
	 * @return the transformed history
	 * @throws IllegalArgumentException if the index is negative
	 */
	private static PatternRuleTrsProvenance reindex(Kind kind, PatternRuleTrsProvenance source, int index) {
		if (index < 0) throw new IllegalArgumentException("Negative pattern index");
		return new PatternRuleTrsProvenance(kind, List.of(), List.of(source), new Position(), index, null);
	}

	/**
	 * Records a construction whose derivation is not yet supported.
	 *
	 * @param reason the explanation
	 * @return an explicit unavailable history
	 */
	public static PatternRuleTrsProvenance unavailable(String reason) {
		return new PatternRuleTrsProvenance(Kind.UNAVAILABLE, List.of(), List.of(), new Position(), 0,
				Objects.requireNonNull(reason));
	}

	/**
	 * Explains missing provenance, including that of any ancestor construction.
	 *
	 * @return the first unsupported reason, or empty for a supported history
	 */
	public Optional<String> unavailableReason() {
		return Optional.ofNullable(this.reason);
	}

	/**
	 * Materializes at most 4096 precise steps for one common parameter value.
	 * For split weakenings this value is assigned to both formal parameters.
	 * The result is only a proposed finite trace; it must still be replayed.
	 *
	 * @param index the nonnegative parameter value
	 * @return the steps, or empty for unsupported histories or exceeded bounds
	 * @throws IllegalArgumentException if the index is negative
	 */
	public Optional<List<Step>> stepsAt(int index) {
		if (index < 0) throw new IllegalArgumentException("Negative pattern index");
		List<Step> steps = new ArrayList<>();
		return this.reason == null && append(index, new Position(), steps, 0) ? Optional.of(List.copyOf(steps)) : Optional.empty();
	}

	/**
	 * Flattens the history into symbolic phases without expanding the parameter.
	 * A phase is still a proposed derivation and must be checked symbolically.
	 *
	 * @return the bounded phase sequence, or empty for unsupported histories
	 */
	Optional<List<Phase>> phases() {
		List<Phase> result = new ArrayList<>();
		return this.reason == null && appendPhases(1, 0, new Position(), result) ?
				Optional.of(List.copyOf(result)) : Optional.empty();
	}

	/**
	 * Composes parameter transformations and fixed enclosing positions.
	 *
	 * @param multiplier the nonnegative coefficient of the common parameter
	 * @param offset the constant parameter or additive shift
	 * @param prefix the enclosing position
	 * @param result the accumulated phases
	 * @return true if all phases fit the bounds
	 */
	private boolean appendPhases(int multiplier, int offset, Position prefix, List<Phase> result) {
		if (result.size() >= MAX_STEPS || multiplier > MAX_STEPS || offset > MAX_STEPS || Thread.currentThread().isInterrupted())
			return false;
		return switch (this.kind) {
			case ORIGINAL, PROPOSITION_9, CONTEXT_SHIFT, TWO_CONTEXT_SHIFTS -> {
				result.add(new Phase(this.kind, this.rules, this.position, prefix, multiplier, offset));
				yield true;
			}
			case UNFOLD -> this.parents.getFirst().appendPhases(multiplier, offset, prefix, result) &&
					this.parents.get(1).appendPhases(multiplier, offset, concatenate(prefix, this.position), result);
			case FIXED -> this.parents.getFirst().appendPhases(0, this.index, prefix, result);
			case SHIFTED -> this.index <= MAX_STEPS - offset &&
					this.parents.getFirst().appendPhases(multiplier, offset + this.index, prefix, result);
			case SPLIT -> this.index <= MAX_STEPS - 2 * offset &&
					this.parents.getFirst().appendPhases(2 * multiplier, 2 * offset + this.index, prefix, result);
			case UNAVAILABLE -> false;
		};
	}

	/**
	 * One original step or a parametric macro, at multiplier*n+offset.
	 * The retained rule list is immutable and follows execution order: all
	 * except the last are repeated; the last is an ordinary or closing step.
	 *
	 * @param kind the leaf construction kind
	 * @param rules the immutable list of original rules in execution order
	 * @param occurrence the recursive RHS occurrence for Proposition 9, the
	 * shifted occurrence for a single context shift, or root otherwise
	 * @param position the fixed enclosing rewrite position
	 * @param multiplier the nonnegative parameter coefficient; zero denotes a fixed count
	 * @param offset the constant parameter or additive shift
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	record Phase(Kind kind, List<RuleTrs> rules, Position occurrence,
			Position position, int multiplier, int offset) {
		/**
		 * Checks whether the macro's repetition count is independent of the parameter.
		 *
		 * @return true if the parameter coefficient is zero
		 */
		boolean fixed() { return this.multiplier == 0; }
	}

	/**
	 * Materializes a construction below an enclosing context.
	 *
	 * @param parameter the current parameter
	 * @param prefix the enclosing context position
	 * @param steps the accumulated steps
	 * @param depth the history depth
	 * @return true if the complete construction fits the bounds
	 */
	private boolean append(int parameter, Position prefix, List<Step> steps, int depth) {
		if (depth > MAX_DEPTH || parameter > MAX_STEPS || steps.size() >= MAX_STEPS ||
				Thread.currentThread().isInterrupted()) return false;
		return switch (this.kind) {
			case ORIGINAL -> {
				steps.add(new Step(this.rules.getFirst(), prefix));
				yield true;
			}
			case PROPOSITION_9 -> appendProposition9(parameter, prefix, steps);
			case CONTEXT_SHIFT -> appendContextShift(parameter, prefix, steps);
			case TWO_CONTEXT_SHIFTS -> appendTwoContextShifts(parameter, prefix, steps);
			case UNFOLD -> this.parents.getFirst().append(parameter, prefix, steps, depth + 1) &&
					this.parents.get(1).append(parameter, concatenate(prefix, this.position), steps, depth + 1);
			case FIXED -> this.parents.getFirst().append(this.index, prefix, steps, depth + 1);
			case SHIFTED -> this.index <= MAX_STEPS - parameter &&
					this.parents.getFirst().append(parameter + this.index, prefix, steps, depth + 1);
			case SPLIT -> this.index <= MAX_STEPS - 2 * parameter &&
					this.parents.getFirst().append(2 * parameter + this.index, prefix, steps, depth + 1);
			case UNAVAILABLE -> false;
		};
	}

	/**
	 * Materializes the pumping and closing steps of Proposition 9.
	 *
	 * @param parameter the number of pumping steps
	 * @param prefix the initial occurrence position
	 * @param steps the accumulated steps
	 * @return true if all steps fit the size bound
	 */
	private boolean appendProposition9(int parameter, Position prefix, List<Step> steps) {
		if (parameter >= MAX_STEPS - steps.size()) return false;
		for (int i = 0; i < parameter; i++) {
			if (Thread.currentThread().isInterrupted()) return false;
			steps.add(new Step(this.rules.getFirst(), prefix));
			prefix = concatenate(prefix, this.position);
		}
		steps.add(new Step(this.rules.get(1), prefix));
		return true;
	}

	/**
	 * Materializes a context shift at a fixed occurrence and its enclosing closure.
	 *
	 * @param parameter the number of shifting steps
	 * @param prefix the position of the enclosing context
	 * @param steps the accumulated steps
	 * @return true if all steps fit the size bound and replay is not interrupted
	 */
	private boolean appendContextShift(int parameter, Position prefix, List<Step> steps) {
		if (parameter >= MAX_STEPS - steps.size()) return false;
		Position shifted = concatenate(prefix, this.position);
		for (int i = 0; i < parameter; i++) {
			if (Thread.currentThread().isInterrupted()) return false;
			steps.add(new Step(this.rules.getFirst(), shifted));
		}
		steps.add(new Step(this.rules.get(1), prefix));
		return true;
	}

	/**
	 * Materializes both reductions at the macro root, then the closing step.
	 * Checks the complete 2*n+1 size with wide arithmetic before expanding.
	 *
	 * @param parameter the common number of steps for each reduction
	 * @param prefix the position of the composed macro
	 * @param steps the accumulated steps
	 * @return true if the complete trace fits and the thread is not interrupted
	 */
	private boolean appendTwoContextShifts(int parameter, Position prefix, List<Step> steps) {
		if (2L * parameter + 1 > MAX_STEPS - steps.size()) return false;
		for (int rule = 0; rule < 2; rule++)
			for (int i = 0; i < parameter; i++) {
				if (Thread.currentThread().isInterrupted()) return false;
				steps.add(new Step(this.rules.get(rule), prefix));
			}
		steps.add(new Step(this.rules.getLast(), prefix));
		return true;
	}

	/**
	 * Concatenates internal positions without changing either one.
	 *
	 * @param prefix the enclosing position
	 * @param suffix the relative position
	 * @return the concatenation
	 */
	private static Position concatenate(Position prefix, Position suffix) {
		for (Integer index : suffix) prefix = prefix.addLast(index);
		return prefix;
	}

	/**
	 * One precise action referring to an original rule object.
	 *
	 * @param rule the original rule
	 * @param position its zero-based rewrite position
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	public record Step(RuleTrs rule, Position position) {}
}
