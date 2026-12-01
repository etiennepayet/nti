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

import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.term.Function;

/**
 * An unfolded fact with a finite derivation over original clauses. Histories
 * are candidates: witness replay checks that each application resolves the
 * selected goal completely without consuming pending suffix goals.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class DerivedFactLp extends UnfoldedRuleLp {
	/** Shared candidate derivation, or null for unavailable ancestry. */
	private final BinaryRuleLpProvenance provenance;

	/**
	 * Stores the fact's current head and immutable history.
	 *
	 * @param head the current specialized head
	 * @param iteration the unfolding iteration
	 * @param provenance the candidate history, or null
	 */
	private DerivedFactLp(Function head, int iteration, BinaryRuleLpProvenance provenance) {
		super(head, iteration);
		this.provenance = provenance;
	}

	/**
	 * Closes the last atom of a binary macro using an already unified fact.
	 * Caller-owned working copies retain all unification bindings. Unsupported
	 * ancestry stays unavailable; no history is inferred from a fact's text.
	 *
	 * @param macro the unified binary macro
	 * @param fact the unified closing fact
	 * @param iteration the resulting iteration
	 * @return the derived fact sharing its head with the working macro
	 */
	public static DerivedFactLp fromMatchedResolution(BinaryRuleLp macro, UnfoldedRuleLp fact, int iteration) {
		return new DerivedFactLp(macro.getHead(), iteration,
				BinaryRuleLpProvenance.compose(macro.provenance(), resolutionOf(fact)));
	}

	/**
	 * Wraps a tracked fact's history as one complete resolution.
	 *
	 * @param fact the original or derived fact
	 * @return the scoped history, or null when untracked
	 */
	static BinaryRuleLpProvenance resolutionOf(UnfoldedRuleLp fact) {
		BinaryRuleLpProvenance history = null;
		if (fact instanceof OriginalFactLp original)
			history = BinaryRuleLpProvenance.original(original.getOriginalFact());
		else if (fact instanceof DerivedFactLp derived)
			history = derived.provenance;
		return BinaryRuleLpProvenance.resolveFact(history);
	}

	/**
	 * Returns the original clauses in execution order for diagnostics.
	 *
	 * @return the immutable trace, or empty when unavailable/interrupted
	 */
	public Optional<List<RuleLp>> getOriginalClauseSequence() {
		return this.provenance == null ? Optional.empty() : this.provenance.clauses();
	}

	/**
	 * Returns actions and nested fact boundaries for checked replay.
	 *
	 * @return the immutable scoped trace, or empty when unavailable/interrupted
	 */
	public Optional<List<LpDerivationStep>> getDerivationSteps() {
		return this.provenance == null ? Optional.empty() : this.provenance.derivationSteps();
	}

	/**
	 * Copies the specialized head, preserving the shared derivation.
	 *
	 * @param iteration the iteration of the copy
	 * @return a fresh fact
	 */
	@Override
	public DerivedFactLp deepCopy(int iteration) {
		return new DerivedFactLp((Function) getHead().deepCopy(), iteration, this.provenance);
	}

	/**
	 * Copies the fact at the same iteration.
	 *
	 * @return a fresh fact
	 */
	@Override
	public DerivedFactLp deepCopy() {
		return deepCopy(getIteration());
	}
}
