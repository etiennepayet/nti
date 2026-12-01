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

import java.util.HashMap;
import java.util.Map;

import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Term;

/**
 * A multi-body unfolding rule whose initial goals have been resolved by
 * tracked facts. The unfolding algorithm keeps its full body, so the number
 * of resolved prefix atoms is retained separately. Unsupported ancestry stays
 * unavailable. Projections retain the complete resolution of their prefix
 * and any suffix goals left pending after the continued call.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class FactPrefixRuleLp extends UnfoldedRuleLp {
	/** Original clause followed by scoped fact derivations, or null. */
	private final BinaryRuleLpProvenance provenance;
	/** Number of initial body atoms already resolved. */
	private final int resolvedPrefix;

	/**
	 * Stores the current specialized rule and its immutable history.
	 *
	 * @param head the current head
	 * @param body the full body, including resolved atoms
	 * @param iteration the unfolding iteration
	 * @param provenance the available history, or null
	 * @param resolvedPrefix the number of resolved initial atoms
	 */
	private FactPrefixRuleLp(Function head, Function[] body, int iteration,
			BinaryRuleLpProvenance provenance, int resolvedPrefix) {
		super(head, body, iteration);
		this.provenance = provenance;
		this.resolvedPrefix = resolvedPrefix;
	}

	/**
	 * Copies an original multi-body clause before prefix resolution.
	 *
	 * @param original the input clause
	 * @param iteration the unfolding iteration
	 * @return a fresh rule with no resolved prefix yet
	 * @throws IllegalArgumentException if the body has fewer than two atoms
	 */
	public static FactPrefixRuleLp fromOriginal(RuleLp original, int iteration) {
		if (original.getBodyLength() < 2)
			throw new IllegalArgumentException("A fact-prefix rule needs multiple body atoms");
		Function[] body = new Function[original.getBodyLength()];
		for (int i = 0; i < body.length; i++) body[i] = original.getBody(i);
		return new FactPrefixRuleLp(original.getHead(), body, iteration,
				BinaryRuleLpProvenance.original(original), 0).deepCopy();
	}

	/**
	 * Records a fact resolution on the already unified working copies.
	 * Untracked facts or a skipped prefix make provenance unavailable.
	 *
	 * @param fact the unified fact
	 * @param bodyIndex the resolved body position
	 * @param iteration the resulting iteration
	 * @return the updated working rule, sharing its current terms
	 */
	public FactPrefixRuleLp afterFact(UnfoldedRuleLp fact, int bodyIndex, int iteration) {
		BinaryRuleLpProvenance history = null;
		if (bodyIndex == this.resolvedPrefix)
			history = BinaryRuleLpProvenance.compose(this.provenance,
					DerivedFactLp.resolutionOf(fact));
		return new FactPrefixRuleLp(this.head, this.body.clone(), iteration, history, bodyIndex + 1);
	}

	/**
	 * Projects the first unresolved atom after its entire prefix has been
	 * resolved. Any following atoms remain pending in the original SLD trace.
	 * Skipped prefixes and unavailable ancestry stay untracked.
	 *
	 * @param bodyIndex the selected body position
	 * @param iteration the resulting iteration
	 * @return a binary projection sharing the current terms
	 */
	public BinaryRuleLp project(int bodyIndex, int iteration) {
		BinaryRuleLpProvenance history = null;
		if (bodyIndex == 0 && this.resolvedPrefix == 0)
			history = BinaryRuleLpProvenance.projectFirst(this.provenance);
		else if (this.resolvedPrefix == bodyIndex)
			history = BinaryRuleLpProvenance.deferSuffix(this.provenance, this.body.length - bodyIndex - 1);
		return new BinaryRuleLp(this.head, this.body[bodyIndex], iteration, history);
	}

	/**
	 * Preserves variable sharing, prefix progress and history during matching.
	 *
	 * @param iteration the new iteration
	 * @return the fresh working rule
	 */
	@Override
	public FactPrefixRuleLp deepCopy(int iteration) {
		Map<Term, Term> copies = new HashMap<>();
		Function head = (Function) this.head.deepCopy(copies);
		Function[] body = new Function[this.body.length];
		for (int i = 0; i < body.length; i++) body[i] = (Function) this.body[i].deepCopy(copies);
		return new FactPrefixRuleLp(head, body, iteration, this.provenance, this.resolvedPrefix);
	}

	/**
	 * Copies the working rule at the same iteration.
	 *
	 * @return the fresh working rule
	 */
	@Override
	public FactPrefixRuleLp deepCopy() {
		return deepCopy(getIteration());
	}
}
