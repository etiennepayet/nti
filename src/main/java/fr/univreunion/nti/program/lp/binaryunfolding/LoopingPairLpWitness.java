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

import static fr.univreunion.nti.program.lp.binaryunfolding.LpSldWitnessReplay.bounded;
import static fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport.checkMacro;
import static fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport.incompatibleMode;
import static fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport.originalActions;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.SoP;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;

/**
 * Exports looping pairs from tracked clauses with fact prefixes and pending suffixes.
 * The macro is reconstructed by SLD unification on fresh, variable-disjoint
 * input clauses. Every macro must return to one active goal, possibly followed
 * by explicitly deferred suffix goals. A joint variant check
 * of its endpoints validates the retained rule for all its instances, preserving
 * variable sharing. Starting
 * from the terminal unit loop, every extension and its incremental DN set
 * are reconstructed before the mode is checked. The starting query must be a
 * variant of the one justified by that fresh analysis; arbitrary instances
 * are not accepted.
 * A finite SLD replay of the stem and first loop pass checks applicability,
 * but infinite continuation follows from the DN/looping-pair construction.
 *
 * <p>Multi-body clauses may have prefixes resolved by original or derived facts.
 * Atoms after the continued call remain pending; the infinite leftmost
 * continuation never selects them. Every action selects the leftmost atom 1.
 * Tuples, pattern terms,
 * inputs/results exceeding 4096 nodes or depth 64, and interrupted extraction
 * decline export. No proof-search result or retained proof term is modified.</p>
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class LoopingPairLpWitness {
	/** Bounds incremental DN reconstruction, whose work grows with suffix length. */
	private static final int MAX_MACROS = 128;
	/** Total original steps in the stem and one loop pass. */
	private static final int MAX_STEPS = 4096;
	/** Prevents instantiation. */
	private LoopingPairLpWitness() {}

	/**
	 * Checks a candidate looping pair against the original input. All macros
	 * except the last form the finite stem; the last is the repeating unit loop.
	 *
	 * @param sequence the looping pair's binary sequence
	 * @param original the input logic program
	 * @param mode the mode claimed by the argument
	 * @param query the claimed starting query
	 * @return the checked leftmost witness, or empty
	 * @throws IllegalArgumentException if a retained origin is not an input clause
	 */
	static Optional<DerivationWitness> extract(List<BinaryRuleLp> sequence,
			Lp original, Mode mode, Function query) {
		if (sequence.isEmpty() || sequence.size() > MAX_MACROS || !bounded(query) ||
				incompatibleMode(original.getMode(), mode, query)) return Optional.empty();
		List<BinaryRuleLp> reconstructed = new ArrayList<>(sequence.size());
		List<LpDerivationStep> trace = new ArrayList<>();
		List<WitnessAction> actions = new ArrayList<>();
		int loopStart = 0;
		for (BinaryRuleLp candidate : sequence) {
			List<LpDerivationStep> steps = candidate.getDerivationSteps().orElse(null);
			if (steps == null || trace.size() + steps.size() > 3 * MAX_STEPS) return Optional.empty();
			List<RuleLp> history = steps.stream().filter(LpDerivationStep.Clause.class::isInstance)
					.map(step -> ((LpDerivationStep.Clause) step).rule()).toList();
			if (actions.size() + history.size() > MAX_STEPS) return Optional.empty();
			BinaryRuleLp fresh = checkMacro(candidate, steps);
			if (fresh == null) return Optional.empty();
			reconstructed.add(fresh);
			loopStart = actions.size();
			List<WitnessAction> macroActions = originalActions(history, original);
			if (macroActions == null) return Optional.empty();
			actions.addAll(macroActions);
			trace.addAll(steps);
		}
		if (!checksChain(reconstructed, mode, query) || !LpSldWitnessReplay.replaySteps(trace, query)) return Optional.empty();
		return Optional.of(new DerivationWitness(DerivationWitness.Strategy.LEFTMOST,
				query.toString(), actions.subList(0, loopStart),
				List.of(actions.subList(loopStart, actions.size())), "root"));
	}

	/**
	 * Rebuilds the terminal unit proof, then prepends every earlier macro in
	 * reverse order. Each addition checks pluggability against the suffix's DN
	 * set before computing the restricted DN set for the extended sequence.
	 * A single DN computation on the whole sequence would not check this
	 * inductive construction. The retained pair's DN set is never trusted.
	 *
	 * @param rules the independently reconstructed macros in execution order
	 * @param mode the checked input mode
	 * @param query the claimed starting query
	 * @return true if the complete looping-pair construction justifies this query
	 */
	private static boolean checksChain(List<BinaryRuleLp> rules, Mode mode, Function query) {
		BinaryRuleLp terminal = rules.getLast();
		SoP tau = new SoP(List.of(terminal));
		if (!terminal.isTauUnitLoop(tau)) return false;
		LoopingPair checked = new LoopingPair(List.of(terminal), tau);
		for (int i = rules.size() - 2; i >= 0; i--) {
			if (Thread.currentThread().isInterrupted()) return false;
			LoopingPair extended = checked.add(rules.get(i));
			if (extended == checked) return false;
			checked = extended;
		}
		Function justified = checked.provesNonTerminationOf(mode);
		return bounded(justified) && justified.isVariantOf(query);
	}

}
