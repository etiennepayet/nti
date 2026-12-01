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

import java.util.ArrayList;
import java.util.List;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.witness.OriginalLpRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Provides shared, bounded validation for logic-program witnesses built from
 * original clauses. Checks cover symbolic macro reconstruction, finite
 * leftmost replay, original clause identities and compatibility with the
 * declared query mode.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class LpWitnessSupport {
	/**
	 * Disables construction.
	 */
	private LpWitnessSupport() {}

	/**
	 * Checks ordinary term kinds, depth, node count and interruption.
	 *
	 * @param term the term to check, possibly null
	 * @return true if the term is supported, fits the structural bounds and
	 * the current thread is not interrupted
	 */
	public static boolean bounded(Term term) { return LpSldWitnessReplay.bounded(term); }

	/**
	 * Replays a finite chain from a singleton query using fresh original clauses.
	 *
	 * @param rules the original clauses in execution order
	 * @param query the starting singleton query
	 * @return true if every leftmost step succeeds within the replay bounds and
	 * the final goal list contains exactly one atom
	 */
	public static boolean replay(List<RuleLp> rules, Function query) {
		return replaySteps(rules.stream()
				.map(rule -> (LpDerivationStep) new LpDerivationStep.Clause(rule)).toList(), query);
	}

	/**
	 * Replays an annotated finite chain from a singleton query using fresh
	 * original clauses. Deferred suffixes remain in the complete goal list.
	 *
	 * @param steps the original actions, fact boundaries and suffix annotations
	 * in execution order
	 * @param query the starting singleton query
	 * @return true if every leftmost step succeeds within the replay bounds and
	 * the final goal list has one active atom before any deferred suffixes
	 */
	public static boolean replaySteps(List<LpDerivationStep> steps, Function query) {
		return LpSldWitnessReplay.replaySteps(steps, query);
	}

	/**
	 * Converts a macro's original clauses into leftmost actions in execution order.
	 *
	 * @param history the original clauses
	 * @param original the input logic program used for identity-based numbering
	 * @return the actions, or null if extraction is interrupted
	 * @throws IllegalArgumentException if a clause is absent from the input
	 */
	public static List<WitnessAction> originalActions(List<RuleLp> history, Lp original) {
		List<WitnessAction> actions = new ArrayList<>(history.size());
		for (RuleLp source : history) {
			if (Thread.currentThread().isInterrupted()) return null;
			actions.add(new WitnessAction(OriginalLpRules.numberOf(original, source), "1"));
		}
		return actions;
	}

	/**
	 * Validates one macro for all its instances, using its original history.
	 * Both endpoints must share one renaming; specialized copies are rejected.
	 *
	 * @param candidate the retained binary rule
	 * @param steps its original clauses, fact boundaries and suffix annotations
	 * in execution order
	 * @return the reconstructed macro, or null when unsupported, inconsistent,
	 * over the replay bounds or interrupted
	 */
	public static BinaryRuleLp checkMacro(BinaryRuleLp candidate, List<LpDerivationStep> steps) {
		if (!bounded(candidate.getHead()) || !bounded(candidate.getBody(0))) return null;
		BinaryRuleLp fresh = LpSldWitnessReplay.reconstructSteps(steps);
		if (fresh == null || !sameClause(fresh, candidate.deepCopy())) return null;
		return fresh;
	}

	/**
	 * Requires one shared renaming for the head and body, preserving variable sharing.
	 *
	 * @param first the fresh original clause
	 * @param second the fresh retained binary clause
	 * @return true if both sides are jointly variants
	 */
	private static boolean sameClause(BinaryRuleLp first, BinaryRuleLp second) {
		Substitution renaming = new Substitution();
		return first.getHead().isVariantOf(second.getHead(), renaming) &&
				first.getBody(0).isVariantOf(second.getBody(0), renaming);
	}

	/**
	 * Checks the declared mode, its predicate, and groundness of input arguments.
	 *
	 * @param declared the original program's mode
	 * @param claimed the argument's mode
	 * @param query the bounded starting atom
	 * @return true if the modes differ, are invalid, or the atom violates the input mode
	 */
	public static boolean incompatibleMode(Mode declared, Mode claimed, Function query) {
		if (claimed == null || declared.getPredSymbol() != claimed.getPredSymbol() ||
				query.getRootSymbol() != claimed.getPredSymbol()) return true;
		int arity = query.getRootSymbol().getArity();
		if (hasInvalidPosition(declared, arity) || hasInvalidPosition(claimed, arity)) return true;
		for (int i = 0; i < arity; i++) {
			if (declared.contains(i) != claimed.contains(i)) return true;
			if (claimed.contains(i) && !query.getChild(i).isGround()) return true;
		}
		return false;
	}

	/**
	 * Checks the range of every input position.
	 *
	 * @param mode the mode to check
	 * @param arity the predicate arity
	 * @return true if a position is not a valid argument index
	 */
	private static boolean hasInvalidPosition(Mode mode, int arity) {
		for (Integer position : mode)
			if (position == null || position < 0 || position >= arity) return true;
		return false;
	}
}
