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
import java.util.Optional;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.recurrentpair.RecurrentPair;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Substitution;

/**
 * Exports independently reconstructed recurrent binary chains under leftmost
 * selection. The recurrent builder supplies the induction: execute chain 2
 * once, then chain 1 {@code h = (n4 + a - m2) / (m1 - n2)} times.
 * Initially {@code a = 0}; the next {@code a} is {@code n3 + n1*h} when
 * {@code t = s} and {@code a + n3 + n1*h} otherwise. Its arithmetic conditions
 * ensure enabled chains and a nonnegative integral {@code h} at every pass. The second block
 * may therefore repeat zero times. Finite SLD replay only checks the first pass.
 * Complete prefix facts and pending suffixes use the same checked macro semantics
 * as looping pairs; the infinite active chain never selects deferred suffixes.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class RecurrentPairLpWitness {
	/**
	 * Disables construction.
	 */
	private RecurrentPairLpWitness() {}

	/**
	 * Rechecks original histories, pair orientation, mode and starting query.
	 *
	 * @param first the first candidate binary macro, or null for an incomplete pair
	 * @param second the second candidate binary macro, or null for an incomplete pair
	 * @param original the input logic program used for clause identities and mode
	 * @param mode the mode claimed by the argument
	 * @param query the claimed starting singleton query
	 * @return the verified leftmost witness, or empty when validation fails,
	 * provenance is unavailable, a bound is exceeded or extraction is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	static Optional<DerivationWitness> extract(BinaryRuleLp first, BinaryRuleLp second,
			Lp original, Mode mode, Function query) {
		if (first == null || second == null || !LpWitnessSupport.bounded(query) ||
				LpWitnessSupport.incompatibleMode(original.getMode(), mode, query)) return Optional.empty();
		List<LpDerivationStep> steps1 = first.getDerivationSteps().orElse(null);
		List<LpDerivationStep> steps2 = second.getDerivationSteps().orElse(null);
		if (steps1 == null || steps2 == null || steps1.size() + steps2.size() > 12288) return Optional.empty();
		BinaryRuleLp checked1 = LpWitnessSupport.checkMacro(first, steps1);
		BinaryRuleLp checked2 = LpWitnessSupport.checkMacro(second, steps2);
		if (checked1 == null || checked2 == null) return Optional.empty();
		RecurrentPair pair = RecurrentPair.tryBuild(checked1.getHead(), checked1.getBody(0),
				checked2.getHead(), checked2.getBody(0));
		if (pair == null || !LpWitnessSupport.bounded(pair.getNonTerminatingTerm()) ||
				!pair.getNonTerminatingTerm().isVariantOf(query)) return Optional.empty();
		if (matches(checked1, pair.getLeft1(), pair.getRight1()) && matches(checked2, pair.getLeft2(), pair.getRight2()))
			return oriented(pair, steps1, steps2, original, query);
		if (matches(checked2, pair.getLeft1(), pair.getRight1()) && matches(checked1, pair.getLeft2(), pair.getRight2()))
			return oriented(pair, steps2, steps1, original, query);
		return Optional.empty();
	}

	/**
	 * Matches both specialized endpoints with one substitution, retaining sharing.
	 *
	 * @param macro the reconstructed binary macro
	 * @param head the specialized head of the recurrent chain
	 * @param body the specialized body of the recurrent chain
	 * @return true if both endpoints are supported, bounded instances of the
	 * macro under the same substitution and the current thread is not interrupted
	 */
	private static boolean matches(BinaryRuleLp macro, Function head, Function body) {
		if (!LpWitnessSupport.bounded(head) || !LpWitnessSupport.bounded(body)) return false;
		Substitution substitution = new Substitution();
		return macro.getHead().isMoreGeneralThan(head, substitution) &&
				macro.getBody(0).isMoreGeneralThan(body, substitution);
	}

	/**
	 * Emits chain 2 first, then the optionally repeated chain 1, after checking
	 * the repetition count and replaying the complete first pass.
	 *
	 * @param pair the independently reconstructed recurrent pair
	 * @param first the original steps and annotations for its first chain
	 * @param second the original steps and annotations for its second chain
	 * @param original the input logic program used for identity-based numbering
	 * @param query the verified starting singleton query
	 * @return the oriented witness, or empty if the repetition count is invalid,
	 * replay fails, a bound is exceeded or extraction is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	private static Optional<DerivationWitness> oriented(RecurrentPair pair,
			List<LpDerivationStep> first, List<LpDerivationStep> second, Lp original, Function query) {
		List<RuleLp> clauses1 = clauses(first);
		List<RuleLp> clauses2 = clauses(second);
		if (clauses1.size() + clauses2.size() > 4096) return Optional.empty();
		long divisor = (long) pair.getM1() - pair.getN2();
		long numerator = (long) pair.getN4() - pair.getM2();
		if (divisor <= 0 || numerator < 0 || numerator % divisor != 0) return Optional.empty();
		long repetitions = numerator / divisor;
		if (second.size() + repetitions * first.size() > 12288 ||
				clauses2.size() + repetitions * clauses1.size() > 4096) return Optional.empty();
		List<LpDerivationStep> pass = new ArrayList<>(second);
		for (long i = 0; i < repetitions; i++) pass.addAll(first);
		if (!LpSldWitnessReplay.replaySteps(pass, query)) return Optional.empty();
		List<WitnessAction> actions1 = LpWitnessSupport.originalActions(clauses1, original);
		List<WitnessAction> actions2 = LpWitnessSupport.originalActions(clauses2, original);
		if (actions1 == null || actions2 == null) return Optional.empty();
		return Optional.of(new DerivationWitness(DerivationWitness.Strategy.LEFTMOST,
				query.toString(), List.of(), List.of(actions2, actions1), "root"));
	}

	/**
	 * Extracts original clause occurrences in execution order. Fact boundaries
	 * and suffix annotations are omitted because they are not JSON actions.
	 *
	 * @param steps the original steps and internal annotations of a chain
	 * @return the unmodifiable list of original clauses, preserving repeated occurrences
	 */
	private static List<RuleLp> clauses(List<LpDerivationStep> steps) {
		return steps.stream().filter(LpDerivationStep.Clause.class::isInstance)
				.map(step -> ((LpDerivationStep.Clause) step).rule()).toList();
	}
}
