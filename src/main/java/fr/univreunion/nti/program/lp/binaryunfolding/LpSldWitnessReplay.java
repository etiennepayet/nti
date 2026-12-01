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

package fr.univreunion.nti.program.lp.binaryunfolding;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.PrologList;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Bounded leftmost SLD reconstruction for witness macros and derived facts.
 * Fact scopes protect pending suffix goals until the selected goal and all its
 * descendants have been resolved. Generic reconstruction preserves the initial
 * head and all goal variables under every unification.
 * Projections retain their suffixes as deferred goals after prefix resolution. These goals
 * remain subject to substitution and size bounds but are never selected.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class LpSldWitnessReplay {
	/** Empty position follows union-find bindings before structural inspection. */
	private static final Position ROOT = new Position();
	/** Shared bound for expanded nodes and the number of pending goals. */
	private static final int MAX_NODES = 4096;

	/** Prevents instantiation. */
	private LpSldWitnessReplay() {}

	/**
	 * Reconstructs the generic macro using original clauses in execution order.
	 * A macro must return to exactly one active goal. Its head is specialized along
	 * with all pending goals, preserving sharing between the two endpoints.
	 *
	 * @param sources the original history
	 * @return the generic macro, or null on unsupported steps or exceeded bounds
	 */
	static BinaryRuleLp reconstruct(List<RuleLp> sources) {
		return reconstructSteps(sources.stream().map(rule -> (LpDerivationStep) new LpDerivationStep.Clause(rule)).toList());
	}

	/**
	 * Reconstructs a binary macro with checked scopes for fact applications.
	 *
	 * @param steps the original clauses and fact boundaries
	 * @return the generic macro, or null on failure
	 */
	static BinaryRuleLp reconstructSteps(List<LpDerivationStep> steps) {
		State state = reconstructState(steps);
		if (state == null || state.activeGoals() != 1) return null;
		return new BinaryRuleLp(state.head, state.goals.getFirst(), 0);
	}

	/**
	 * Reconstructs a fact independently: its complete derivation must end with
	 * no goals. The result is the generic head specialized by every SLD step.
	 *
	 * @param steps the original clauses and fact boundaries
	 * @return the reconstructed fact head, or null on failure
	 */
	static Function reconstructFact(List<LpDerivationStep> steps) {
		State state = reconstructState(steps);
		if (state == null || !state.goals.isEmpty()) return null;
		return state.head;
	}

	/**
	 * Starts generic reconstruction with fresh copies of the first clause.
	 *
	 * @param steps the scoped trace
	 * @return its final state, or null when unsupported or invalid
	 */
	private static State reconstructState(List<LpDerivationStep> steps) {
		if (unsupportedTrace(steps) ||
				!(steps.getFirst() instanceof LpDerivationStep.Clause(RuleLp first, boolean projection)) ||
				unsupported(first) || projection && first.getBodyLength() < 2) return null;
		RuleLp fresh = copy(first);
		int deferred = projection ? fresh.getBodyLength() - 1 : 0;
		return run(new State(fresh.getHead(), body(fresh), deferred), steps.subList(1, steps.size()));
	}

	/**
	 * Replays the complete stem and first loop pass on original clauses, checking
	 * every fact application against its protected pending suffix.
	 *
	 * @param steps the original steps and scope boundaries
	 * @param query the starting singleton query
	 * @return true if the trace succeeds and ends with one active goal, followed
	 * by any explicitly deferred suffixes
	 */
	static boolean replaySteps(List<LpDerivationStep> steps, Function query) {
		if (!bounded(query) || unsupportedTrace(steps)) return false;
		State state = run(new State(null, List.of((Function) query.deepCopy()), 0), steps);
		return state != null && state.activeGoals() == 1;
	}

	/**
	 * Bounds original actions separately from the internal scope events.
	 *
	 * @param steps the complete trace
	 * @return true if the trace is empty, exceeds a bound or extraction is interrupted
	 */
	private static boolean unsupportedTrace(List<LpDerivationStep> steps) {
		if (steps.isEmpty() || steps.size() > 3 * MAX_NODES || Thread.currentThread().isInterrupted()) return true;
		return steps.stream().filter(LpDerivationStep.Clause.class::isInstance).count() > MAX_NODES;
	}

	/**
	 * Executes a scoped trace. A stack records how many trailing goals belong
	 * to the caller of each fact. Leftmost resolution may specialize these
	 * goals but cannot select them until the corresponding scope is closed.
	 *
	 * @param initial the initial replay state
	 * @param steps the remaining scoped steps
	 * @return the final state, or null on invalid boundaries or SLD failure
	 */
	private static State run(State initial, List<LpDerivationStep> steps) {
		State state = initial;
		ArrayDeque<Integer> suffixes = new ArrayDeque<>();
		for (LpDerivationStep step : steps) {
			if (Thread.currentThread().isInterrupted()) return null;
			state = applyStep(state, step, suffixes);
			if (state == null) return null;
		}
		return suffixes.isEmpty() ? state : null;
	}

	/**
	 * Applies one action or fact boundary while protecting the caller's suffix.
	 *
	 * @param state the current goals and optional generic head
	 * @param step the next action or boundary
	 * @param suffixes the nested counts of protected suffix goals
	 * @return the resulting state, or null on invalid scope or SLD failure
	 */
	private static State applyStep(State state, LpDerivationStep step, ArrayDeque<Integer> suffixes) {
		if (step instanceof LpDerivationStep.DeferSuffix(int goals))
			return suffixes.isEmpty() ? state.deferSuffix(goals) : null;
		if (step == LpDerivationStep.Boundary.END_FACT) {
			if (suffixes.isEmpty() || state.goals.size() != suffixes.pop()) return null;
			return state;
		}
		if (state.activeGoals() == 0 || !suffixes.isEmpty() && state.goals.size() <= suffixes.peek()) return null;
		if (step == LpDerivationStep.Boundary.BEGIN_FACT) {
			suffixes.push(state.goals.size() - 1);
			return state;
		}
		return applyClause(state, step, !suffixes.isEmpty());
	}

	/**
	 * Checks a clause application against active goals and finite fact scopes.
	 *
	 * @param state the complete current goals
	 * @param step the expected original clause action
	 * @param insideFact whether a finite fact derivation is in progress
	 * @return the next state, or null for an unsupported action
	 */
	private static State applyClause(State state, LpDerivationStep step, boolean insideFact) {
		if (!(step instanceof LpDerivationStep.Clause(RuleLp rule, boolean projection))) return null;
		if (projection && (insideFact || state.activeGoals() != 1 || rule.getBodyLength() < 2)) return null;
		if (!insideFact && state.activeGoals() > 1 && !rule.isFact()) return null;
		return state.resolve(rule, projection);
	}

	/**
	 * Checks every original clause before copying. A shared budget covers its
	 * whole body, counting repeated occurrences of shared terms.
	 *
	 * @param source the original clause
	 * @return true if its terms are unsupported or exceed the structural bounds
	 */
	static boolean unsupported(RuleLp source) {
		if (!bounded(source.getHead()) || source.getBodyLength() > MAX_NODES) return true;
		return unsupportedGoals(body(source));
	}

	/**
	 * Copies a whole clause with one variable map for its head and all atoms.
	 *
	 * @param source the bounded input clause
	 * @return a variable-disjoint variant
	 */
	private static RuleLp copy(RuleLp source) {
		Map<Term, Term> copies = new HashMap<>();
		Function head = (Function) source.getHead().deepCopy(copies);
		Function[] body = new Function[source.getBodyLength()];
		for (int i = 0; i < body.length; i++) body[i] = (Function) source.getBody(i).deepCopy(copies);
		return new RuleLp(head, body);
	}

	/**
	 * Collects the body atoms in execution order.
	 *
	 * @param source the clause
	 * @return its body
	 */
	private static List<Function> body(RuleLp source) {
		List<Function> result = new ArrayList<>(source.getBodyLength());
		for (int i = 0; i < source.getBodyLength(); i++) result.add(source.getBody(i));
		return result;
	}

	/**
	 * A private replay state. The optional head anchors generic reconstruction;
	 * concrete replay only retains the pending goal list.
	 *
	 * @param head the generic initial head, or null for concrete replay
	 * @param goals the pending goals in selection order
	 * @param deferred the trailing goals left pending by projections;
	 * these are preserved and specialized, but never selected by this macro
	 */
	private record State(Function head, List<Function> goals, int deferred) {
		/**
		 * Marks a suffix only after the entire preceding prefix was resolved.
		 * The complete list and its shared variables are retained unchanged.
		 *
		 * @param count the positive number of newly deferred goals
		 * @return the state with one active goal, or null on an incorrect count
		 */
		private State deferSuffix(int count) {
			if (count != activeGoals() - 1) return null;
			return new State(this.head, this.goals, this.deferred + count);
		}

		/**
		 * Counts goals that still belong to the current macro or fact derivation.
		 *
		 * @return the number of goals before the deferred suffix
		 */
		private int activeGoals() { return this.goals.size() - this.deferred; }

		/**
		 * Resolves the first goal and propagates unification to all remaining
		 * goals and the initial head. Copies share one variable map, so a fact
		 * binding variables used in later goals cannot be silently forgotten.
		 *
		 * @param source the next original clause or fact
		 * @param projection whether to defer the suffix of this clause's body
		 * @return the normalized state, or null on failure
		 */
		private State resolve(RuleLp source, boolean projection) {
			if (this.goals.isEmpty() || unsupported(source)) return null;
			RuleLp fresh = copy(source);
			Function selected = this.goals.getFirst();
			if (!selected.unifyWith(fresh.getHead()) || !bounded(selected)) return null;
			List<Function> remaining = body(fresh);
			remaining.addAll(this.goals.subList(1, this.goals.size()));
			if ((this.head != null && !bounded(this.head)) || unsupportedGoals(remaining)) return null;
			Map<Term, Term> copies = new HashMap<>();
			Function copiedHead = null;
			if (this.head != null) copiedHead = (Function) this.head.deepCopy(copies);
			List<Function> copiedGoals = remaining.stream()
					.map(goal -> (Function) goal.deepCopy(copies))
					.toList();
			int pending = this.deferred + (projection ? source.getBodyLength() - 1 : 0);
			return new State(copiedHead, copiedGoals, pending);
		}
	}

	/**
	 * Checks the entire pending goal list against one node budget.
	 *
	 * @param goals the pending goals
	 * @return true if a goal is unsupported, the shared structural budget is
	 * exceeded, or the current thread is interrupted
	 */
	private static boolean unsupportedGoals(List<Function> goals) {
		if (goals.size() > MAX_NODES || Thread.currentThread().isInterrupted()) return true;
		int[] size = new int[1];
		for (Function goal : goals)
			if (!bounded(goal, 0, size)) return true;
		return false;
	}

	/**
	 * Checks supported term kinds, depth and expanded size before copying.
	 *
	 * @param term the term
	 * @return true if the term is supported and bounded
	 */
	static boolean bounded(Term term) {
		return bounded(term, 0, new int[1]);
	}

	/**
	 * Follows bindings and counts shared subterms at every occurrence.
	 *
	 * @param term the subtree
	 * @param depth its depth
	 * @param size the shared node counter
	 * @return true if the subtree fits the structural bounds
	 */
	private static boolean bounded(Term term, int depth, int[] size) {
		if (term == null || depth > 64 || ++size[0] > MAX_NODES || Thread.currentThread().isInterrupted())
			return false;
		term = term.get(ROOT);
		if (term instanceof Variable) return true;
		if (term instanceof PrologList list)
			return list.get(0) == null || bounded(list.get(0), depth + 1, size) &&
					bounded(list.get(1), depth + 1, size);
		if (!(term instanceof Function function)) return false;
		for (int i = 0; i < function.getRootSymbol().getArity(); i++)
			if (!bounded(function.getChild(i), depth + 1, size)) return false;
		return true;
	}
}
