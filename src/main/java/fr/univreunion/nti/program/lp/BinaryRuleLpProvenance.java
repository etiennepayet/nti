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

package fr.univreunion.nti.program.lp;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

/**
 * Immutable, shared history of SLD steps in supported binary macros and facts. A leaf
 * retains an input object identity, never a textual reconstruction. Composition
 * costs constant time; the ordered trace is expanded only for witness export.
 * Histories exceeding the step bound become unavailable without affecting rules.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class BinaryRuleLpProvenance {
	/** Maximum number of original SLD steps in one macro. */
	private static final int MAX_STEPS = 4096;
	/** Original clause for a leaf, null for a composition. */
	private final RuleLp original;
	/** First history for a composition, null for a leaf. */
	private final BinaryRuleLpProvenance first;
	/** Second history for a composition, null for a leaf. */
	private final BinaryRuleLpProvenance second;
	/** Number of leaves, counting repeated occurrences of shared histories. */
	private final int steps;
	/** Whether this node scopes the first history as a complete fact resolution. */
	private final boolean factResolution;
	/** Whether this leaf projects the first atom and retains its pending suffix. */
	private final boolean firstProjection;
	/** Number of suffix goals deferred after the first history, zero otherwise. */
	private final int suffixGoals;

	/**
	 * Stores a leaf or a composition.
	 *
	 * @param original the original clause, or null for a composition
	 * @param first the first history, or null for a leaf
	 * @param second the second history, or null for a leaf
	 * @param steps the number of original steps
	 * @param factResolution whether this node wraps a complete fact resolution
	 * @param firstProjection whether this leaf projects the first body atom
	 * @param suffixGoals the number of goals deferred after the first history
	 */
	private BinaryRuleLpProvenance(RuleLp original, BinaryRuleLpProvenance first,
			BinaryRuleLpProvenance second, int steps, boolean factResolution, boolean firstProjection, int suffixGoals) {
		this.original = original;
		this.first = first;
		this.second = second;
		this.steps = steps;
		this.factResolution = factResolution;
		this.firstProjection = firstProjection;
		this.suffixGoals = suffixGoals;
	}

	/**
	 * Retains a single input clause identity.
	 *
	 * @param original the input clause or fact
	 * @return its leaf history
	 */
	static BinaryRuleLpProvenance original(RuleLp original) {
		return new BinaryRuleLpProvenance(original, null, null, 1, false, false, 0);
	}

	/**
	 * Retains a direct first-atom projection, including its original suffix.
	 * Only an untouched original leaf can acquire this annotation.
	 *
	 * @param history the original history, possibly unavailable
	 * @return the annotated leaf, or null for unsupported ancestry
	 */
	static BinaryRuleLpProvenance projectFirst(BinaryRuleLpProvenance history) {
		if (history == null || history.original == null || history.original.getBodyLength() < 2) return null;
		return new BinaryRuleLpProvenance(history.original, null, null, 1, false, true, 0);
	}

	/**
	 * Defers a suffix after the retained prefix resolution, in constant time.
	 * An empty suffix needs no annotation; missing ancestry remains unavailable.
	 *
	 * @param history the clause and complete prefix derivations
	 * @param goals the number of pending suffix goals
	 * @return the shared annotated history, or null when unavailable
	 */
	static BinaryRuleLpProvenance deferSuffix(BinaryRuleLpProvenance history, int goals) {
		if (history == null || goals == 0) return history;
		if (goals < 0) throw new IllegalArgumentException("Negative suffix size");
		return new BinaryRuleLpProvenance(null, history, null, history.steps, false, false, goals);
	}

	/**
	 * Concatenates available histories within the step bound.
	 *
	 * @param first the source history, possibly null
	 * @param second the continuation history, possibly null
	 * @return the shared composition, or null when unavailable
	 */
	static BinaryRuleLpProvenance compose(BinaryRuleLpProvenance first, BinaryRuleLpProvenance second) {
		if (first == null || second == null || first.steps + second.steps > MAX_STEPS) return null;
		return new BinaryRuleLpProvenance(null, first, second, first.steps + second.steps, false, false, 0);
	}

	/**
	 * Marks a complete fact application without expanding its shared history.
	 *
	 * @param fact the fact's derivation, possibly unavailable
	 * @return the scoped history, or null when unavailable
	 */
	static BinaryRuleLpProvenance resolveFact(BinaryRuleLpProvenance fact) {
		if (fact == null) return null;
		return new BinaryRuleLpProvenance(null, fact, null, fact.steps, true, false, 0);
	}

	/**
	 * Returns a direct origin only for an unprojected leaf.
	 *
	 * @return the input clause, or empty for a composition or suffix projection
	 */
	Optional<RuleLp> directOriginal() {
		return this.firstProjection ? Optional.empty() : Optional.ofNullable(this.original);
	}

	/**
	 * Iteratively traverses the history, including repeated shared subtrees.
	 * No recursion is used, even for a chain of 4096 clauses.
	 *
	 * @return the immutable ordered trace, or empty on interruption
	 */
	Optional<List<RuleLp>> clauses() {
		List<RuleLp> result = new ArrayList<>(this.steps);
		ArrayDeque<BinaryRuleLpProvenance> pending = new ArrayDeque<>();
		pending.push(this);
		while (!pending.isEmpty()) {
			if (Thread.currentThread().isInterrupted()) return Optional.empty();
			BinaryRuleLpProvenance node = pending.pop();
			if (node.original != null) result.add(node.original);
			else if (node.second == null) pending.push(node.first);
			else {
				pending.push(node.second);
				pending.push(node.first);
			}
		}
		return Optional.of(List.copyOf(result));
	}
	/**
	 * Expands original actions, fact scopes and suffix annotations in execution order. Iterative
	 * traversal avoids recursion through deeply nested construction histories.
	 * Each fact application adds two boundary events; a combined projection
	 * adds one suffix event. These annotations never become JSON actions.
	 *
	 * @return the immutable scoped trace, or empty on interruption or excess size
	 */
	Optional<List<LpDerivationStep>> derivationSteps() {
		List<LpDerivationStep> result = new ArrayList<>();
		ArrayDeque<Visit> pending = new ArrayDeque<>();
		pending.push(new Visit(this, false));
		while (!pending.isEmpty()) {
			if (Thread.currentThread().isInterrupted() || result.size() >= 3 * MAX_STEPS)
				return Optional.empty();
			expand(pending.pop(), result, pending);
		}
		return Optional.of(List.copyOf(result));
	}

	/**
	 * Expands one traversal frame without recursing through shared histories.
	 *
	 * @param visit the current frame
	 * @param result the emitted actions and annotations
	 * @param pending the remaining traversal frames
	 */
	private static void expand(Visit visit, List<LpDerivationStep> result, ArrayDeque<Visit> pending) {
		BinaryRuleLpProvenance node = visit.node();
		if (visit.closing()) {
			result.add(node.factResolution ? LpDerivationStep.Boundary.END_FACT :
					new LpDerivationStep.DeferSuffix(node.suffixGoals));
		} else if (node.original != null) {
			result.add(new LpDerivationStep.Clause(node.original, node.firstProjection));
		} else if (node.second == null) {
			if (node.factResolution) result.add(LpDerivationStep.Boundary.BEGIN_FACT);
			pending.push(new Visit(node, true));
			pending.push(new Visit(node.first, false));
		} else {
			pending.push(new Visit(node.second, false));
			pending.push(new Visit(node.first, false));
		}
	}

	/**
	 * A traversal frame, optionally closing a fact scope or deferring a suffix.
	 *
	 * @param node the history node
	 * @param closing whether to emit its closing boundary
	 */
	private record Visit(BinaryRuleLpProvenance node, boolean closing) {}

}
