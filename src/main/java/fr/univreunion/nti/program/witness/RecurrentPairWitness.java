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

package fr.univreunion.nti.program.witness;

import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.program.recurrentpair.RecurrentPair;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.ruleunfolding.comp.UnfoldedRuleTrsComp;

/**
 * Exports recurrent pairs after verifying both finite chains against input
 * rules. The blocks are ordered as the second chain followed by the first.
 * <p>
 * Write d = m1 - n2. At the start of pass k the focused term is
 * c1[c2^a[s],c2^m2[s]], initially with a = 0. Execute chain 2 once, then
 * chain 1 h = (n4 + a - m2) / d times. The next exponent is
 * a' = n3 + n1*h when t = s, and a' = a + n3 + n1*h otherwise.
 * The recurrent-pair conditions ensure d &gt; 0, n2 &lt;= m2 &lt;= n4,
 * and divisibility of n1, n3 and n4-m2 by d. Thus h is a natural number,
 * every chain-1 application is enabled, and a' is a nonnegative multiple
 * of d. This establishes infinitely many passes, including when h = 0.
 * <p>
 * Each verified chain may leave its result below a context. Closure under
 * substitution and contexts permits the next chain at that focused result.
 * If either chain has such a context, all exported positions become
 * {@code any}, with prefix {@code root}: selecting the accumulated focus
 * followed by each verified position realizes the same infinite derivation.
 * No finite sample or arbitrary choice of positions is assumed to prove it.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class RecurrentPairWitness {
	/** This class cannot be instantiated. */
	private RecurrentPairWitness() {}

	/**
	 * Exports a certified pair using the two derivations of its composed triple.
	 * Symbolic endpoint checks recover the orientation, even when the pair
	 * builder swapped or specialized the supplied chains.
	 *
	 * @param trs the original TRS providing the rule numbering
	 * @param pair the recurrent pair accepted by the proof
	 * @param unfolded the composed triple supplying both derivations
	 * @return the verified witness, or an empty optional if provenance is missing
	 * or neither orientation reproduces the certified chains
	 */
	public static Optional<DerivationWitness> from(
			Trs trs, RecurrentPair pair, UnfoldedRuleTrsComp unfolded) {
		UnfoldingDerivation first = unfolded.getDerivation();
		UnfoldingDerivation second = UnfoldingDerivation.of(unfolded.getSecond());
		if (first == null || second == null) return Optional.empty();
		return oriented(trs, pair, first, second)
				.or(() -> oriented(trs, pair, second, first));
	}

	/**
	 * Verifies one association between the stored derivations and the pair.
	 * Positions are widened only after both chains have passed precise replay.
	 *
	 * @param trs the original TRS
	 * @param pair the accepted recurrent pair
	 * @param first the proposed derivation of chain 1
	 * @param second the proposed derivation of chain 2
	 * @return the witness, or an empty optional if either endpoint check fails
	 */
	private static Optional<DerivationWitness> oriented(Trs trs, RecurrentPair pair,
			UnfoldingDerivation first, UnfoldingDerivation second) {
		Optional<List<WitnessAction>> actions1 = first.chain(trs, pair.getLeft1(), pair.getRight1());
		if (actions1.isEmpty()) return Optional.empty();
		Optional<List<WitnessAction>> actions2 = second.chain(trs, pair.getLeft2(), pair.getRight2());
		if (actions2.isEmpty()) return Optional.empty();
		boolean any = first.hasContext() || second.hasContext();
		return Optional.of(new DerivationWitness(DerivationWitness.Strategy.REWRITING,
				pair.getNonTerminatingTerm().deepCopy().toFunction().toString(), List.of(),
				List.of(positions(actions2.get(), any), positions(actions1.get(), any)), "root"));
	}

	/**
	 * Keeps precise positions when both chain results remain at the root.
	 *
	 * @param actions the symbolically verified precise actions
	 * @param any whether accumulated contexts require arbitrary positions
	 * @return the actions with positions suitable for all passes
	 */
	private static List<WitnessAction> positions(List<WitnessAction> actions, boolean any) {
		return any ? actions.stream().map(action ->
				new WitnessAction(action.ruleNumber(), "any")).toList() : actions;
	}
}
