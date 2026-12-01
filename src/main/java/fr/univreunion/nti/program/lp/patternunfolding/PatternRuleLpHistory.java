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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.List;

import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.UnfoldedRuleLp;

/**
 * Retains immutable original-clause histories, complete fact scopes
 * and pending suffix annotations. Composition shares histories in constant
 * time; iterative expansion is bounded to 4096 actions and 12,288 events.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class PatternRuleLpHistory {
	/** An action or annotation, null for a composition. */
	private final LpDerivationStep step;
	/** First and second histories of a composition, null for an event. */
	private final PatternRuleLpHistory first;
	private final PatternRuleLpHistory second;
	/** Original action count, including repeated shared occurrences. */
	private final int size;
	/** Total event count, including internal annotations. */
	private final int events;

	/**
	 * Stores one bounded event or shared composition.
	 *
	 * @param step the event, or null for a composition
	 * @param first the first history, or null for an event
	 * @param second the second history, or null for an event
	 * @param size the original action count
	 * @param events the total event count
	 */
	private PatternRuleLpHistory(LpDerivationStep step, PatternRuleLpHistory first,
			PatternRuleLpHistory second, int size, int events) {
		this.step = step;
		this.first = first;
		this.second = second;
		this.size = size;
		this.events = events;
	}

	/**
	 * Records one original clause before any prefix resolution or projection.
	 *
	 * @param source the candidate input clause or fact
	 * @return its history, or null for an unfolded source without an input identity
	 */
	static PatternRuleLpHistory start(RuleLp source) {
		return source instanceof UnfoldedRuleLp ? null : event(new LpDerivationStep.Clause(source));
	}

	/**
	 * Lifts the first atom of an original non-fact clause.
	 *
	 * @param source the candidate original clause
	 * @param bodyIndex the selected zero-based body position
	 * @return the projected history, or null for an unsupported origin or position
	 */
	static PatternRuleLpHistory original(RuleLp source, int bodyIndex) {
		if (bodyIndex != 0 || source.isFact()) return null;
		return project(start(source), source.getBodyLength() - 1);
	}

	/**
	 * Prepends an original first-atom projection to a continuation.
	 *
	 * @param source the original clause to apply
	 * @param bodyIndex the selected zero-based body position
	 * @param rest the continuation, possibly unavailable
	 * @return the bounded shared chain, or null for unsupported ancestry
	 */
	static PatternRuleLpHistory prepend(RuleLp source, int bodyIndex, PatternRuleLpHistory rest) {
		return compose(original(source, bodyIndex), rest);
	}

	/**
	 * Concatenates available histories without expanding their shared events.
	 *
	 * @param first the first history, possibly unavailable
	 * @param second the continuation, possibly unavailable
	 * @return the composition, or null for missing ancestry or exceeded bounds
	 */
	static PatternRuleLpHistory compose(PatternRuleLpHistory first, PatternRuleLpHistory second) {
		if (first == null || second == null || first.size + second.size > 4096 ||
				first.events + second.events > 12288) return null;
		return new PatternRuleLpHistory(null, first, second, first.size + second.size, first.events + second.events);
	}

	/**
	 * Records a complete application of an original or finitely derived fact.
	 * Nested scopes protect all caller goals. The complete original trace is
	 * checked on export; retaining it does not certify the candidate fact.
	 *
	 * @param prefix the current original clause and resolved prefix
	 * @param fact the candidate fact used by unfolding
	 * @return the extended history, or null for unsupported provenance
	 */
	static PatternRuleLpHistory afterFact(PatternRuleLpHistory prefix, PatternRuleLp fact) {
		PatternRuleLpHistory history = fact.history();
		if (!fact.isFact() || history == null) return null;
		PatternRuleLpHistory scoped = compose(event(LpDerivationStep.Boundary.BEGIN_FACT),
				compose(history, event(LpDerivationStep.Boundary.END_FACT)));
		return compose(prefix, scoped);
	}

	/**
	 * Marks suffix goals after all preceding atoms have been resolved.
	 * A direct first projection uses the compact clause annotation.
	 *
	 * @param history the original clause and complete prefix history
	 * @param suffix the number of atoms following the continued call
	 * @return the projected history, or null for unavailable ancestry
	 */
	static PatternRuleLpHistory project(PatternRuleLpHistory history, int suffix) {
		if (history == null || suffix == 0) return history;
		if (history.step instanceof LpDerivationStep.Clause(RuleLp source, boolean projection) &&
				!projection && suffix == source.getBodyLength() - 1)
			return event(new LpDerivationStep.Clause(source, true));
		return compose(history, event(new LpDerivationStep.DeferSuffix(suffix)));
	}

	/**
	 * Wraps an action or annotation in an immutable leaf.
	 *
	 * @param step the event to retain
	 * @return its single-event history
	 */
	private static PatternRuleLpHistory event(LpDerivationStep step) {
		return new PatternRuleLpHistory(step, null, null, step instanceof LpDerivationStep.Clause ? 1 : 0, 1);
	}

	/**
	 * Returns the number of original clause occurrences.
	 *
	 * @return the action count, excluding annotations
	 */
	int size() { return this.size; }

	/**
	 * Expands the trace iteratively, including repeated shared histories.
	 *
	 * @return the immutable ordered trace, or null on interruption
	 */
	List<LpDerivationStep> steps() {
		List<LpDerivationStep> result = new ArrayList<>(this.events);
		ArrayDeque<PatternRuleLpHistory> pending = new ArrayDeque<>();
		pending.push(this);
		while (!pending.isEmpty()) {
			if (Thread.currentThread().isInterrupted()) return null;
			PatternRuleLpHistory node = pending.pop();
			if (node.step != null) result.add(node.step);
			else {
				pending.push(node.second);
				pending.push(node.first);
			}
		}
		return List.copyOf(result);
	}
}
