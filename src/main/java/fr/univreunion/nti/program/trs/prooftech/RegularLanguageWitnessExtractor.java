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
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE. See the
 * GNU Lesser General Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public License
 * along with NTI. If not, see <https://www.gnu.org/licenses/>.
 */

package fr.univreunion.nti.program.trs.prooftech;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Optional;
import java.util.Set;

import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.OriginalTrsRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Bounded, optional extraction of a ground loop from an automaton's accepted
 * term. This does not change the automaton proof or restart other techniques.
 * Only a replayed path ending in an exact occurrence of an ancestor term is
 * exported: closure under contexts then justifies infinitely many passes.
 *
 * <p>This class supports JSON witness export for
 * {@link TechRegularLanguageNonTermination}, which implements Technique 27 of
 * J. Endrullis and H. Zantema,
 * <a href="https://doi.org/10.4230/LIPIcs.RTA.2015.160">Proving
 * non-termination by finite automata</a>, RTA 2015, LIPIcs 36, pp. 160--176.
 * The bounded loop search implemented here is an additional extraction step
 * in NTI, separate from that automaton-based proof technique. Failure to
 * extract a loop does not invalidate the regular-language certificate.
 *
 * @see TechRegularLanguageNonTermination
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class RegularLanguageWitnessExtractor {
	/** Deterministic limits; extraction does not depend on a wall-clock timeout. */
	static final Limits DEFAULT_LIMITS = new Limits(12, 512, 20_000, 64, 2_048);

	private final List<InputRule> rules;
	private final Limits limits;
	private final ArrayDeque<Node> pending = new ArrayDeque<>();
	private final Set<String> visited = new HashSet<>();
	private int attempts;

	/**
	 * Creates one bounded search with the certificate's rule order.
	 *
	 * @param rules the rules with their current original-input numbers
	 * @param limits the search bounds
	 */
	private RegularLanguageWitnessExtractor(List<InputRule> rules, Limits limits) {
		this.rules = rules;
		this.limits = limits;
	}

	/**
	 * Extracts a loop on demand, numbering the retained rules by input identity.
	 * Missing original rules are rejected even if they would not occur in the
	 * extracted loop. Reordering the same objects preserves the search order.
	 *
	 * @param original the original input TRS used for numbering
	 * @param certifiedRules the original rules retained by the automaton proof
	 * @param start the accepted ground term
	 * @param limits the search bounds
	 * @return the verified witness, or empty on interruption or unsuccessful search
	 * @throws IllegalArgumentException if a certified rule is absent from the input
	 */
	static Optional<DerivationWitness> extract(Trs original, List<RuleTrs> certifiedRules,
			Term start, Limits limits) {
		if (Thread.currentThread().isInterrupted()) return Optional.empty();
		List<InputRule> rules = certifiedRules.stream().map(rule ->
				new InputRule(rule, OriginalTrsRules.numberOf(original, rule))).toList();
		RegularLanguageWitnessExtractor search = new RegularLanguageWitnessExtractor(rules, limits);
		if (search.isUnsupported(start) || certifiedRules.stream().anyMatch(RuleTrs::isGeneralized))
			return Optional.empty();
		return search.search(start.deepCopy());
	}

	/**
	 * Searches breadth first, checking loops before discarding already seen terms.
	 *
	 * @param start the private copy of the accepted term
	 * @return the first verified loop within the bounds, or empty
	 */
	private Optional<DerivationWitness> search(Term start) {
		this.pending.add(new Node(start, null, null, null, 0));
		this.visited.add(start.toString());
		while (!this.pending.isEmpty() && canContinue()) {
			Node node = this.pending.remove();
			if (node.depth() < this.limits.maxDepth()) {
				Optional<DerivationWitness> result = expand(node);
				if (result.isPresent()) return result;
			}
		}
		return Optional.empty();
	}

	/**
	 * Tries each rule at each position in deterministic order.
	 *
	 * @param node the node to expand
	 * @return a verified witness, or empty
	 */
	private Optional<DerivationWitness> expand(Node node) {
		for (Position position : node.term()) {
			for (InputRule rule : this.rules) {
				if (!canContinue()) return Optional.empty();
				this.attempts++;
				Term target = rewrite(node.term(), rule.rule(), position);
				if (isUnsupported(target)) continue;
				Node next = new Node(target, node, rule, position, node.depth() + 1);
				Optional<DerivationWitness> result = findLoop(next);
				if (result.isPresent()) return result;
				retain(next);
			}
		}
		return Optional.empty();
	}

	/**
	 * Adds a new state only while the retained-state bound permits it.
	 *
	 * @param node the newly reached node
	 */
	private void retain(Node node) {
		if (this.visited.size() < this.limits.maxStates() && this.visited.add(node.term().toString()))
			this.pending.add(node);
	}

	/**
	 * Looks for an exact ancestor occurrence, including the root for a cycle.
	 *
	 * @param last the endpoint after at least one rewrite
	 * @return a replayed witness, or empty
	 */
	private Optional<DerivationWitness> findLoop(Node last) {
		for (Node ancestor = last.parent(); ancestor != null; ancestor = ancestor.parent()) {
			for (Position occurrence : last.term()) {
				if (Thread.currentThread().isInterrupted()) return Optional.empty();
				if (last.term().get(occurrence).deepEquals(ancestor.term()))
					return verifiedWitness(last, ancestor, occurrence);
			}
		}
		return Optional.empty();
	}

	/**
	 * Replays every recorded step on fresh rule copies and checks the final
	 * occurrence. The prefix leads from the accepted term to the loop source;
	 * the nonempty suffix maps that source t to C[t]. All positions are precise.
	 *
	 * @param last the final search node
	 * @param loopStart the ancestor where the repeating suffix starts
	 * @param occurrence the occurrence of the loop source in the final term
	 * @return the witness only if the complete reconstruction checks successfully
	 */
	private Optional<DerivationWitness> verifiedWitness(Node last, Node loopStart, Position occurrence) {
		List<Node> path = new ArrayList<>();
		Node root = last;
		while (root.parent() != null) {
			path.add(root);
			root = root.parent();
		}
		Collections.reverse(path);
		Term current = root.term().deepCopy();
		for (Node step : path) {
			if (Thread.currentThread().isInterrupted()) return Optional.empty();
			current = rewrite(current, step.rule().rule(), step.position());
			if (current == null || !current.deepEquals(step.term())) return Optional.empty();
		}
		Term repeated = current.get(occurrence);
		if (repeated == null || !repeated.deepEquals(loopStart.term())) return Optional.empty();
		List<WitnessAction> actions = path.stream().map(step ->
				WitnessAction.at(step.rule().number(), step.position())).toList();
		return Optional.of(new DerivationWitness(DerivationWitness.Strategy.REWRITING,
				root.term().toString(), actions.subList(0, loopStart.depth()),
				List.of(actions.subList(loopStart.depth(), actions.size())),
				WitnessAction.formatPosition(occurrence)));
	}

	/**
	 * Rewrites without modifying the source or the original rule.
	 *
	 * @param source the ground source term
	 * @param original the original rule
	 * @param position the selected zero-based position
	 * @return the target, or null if matching fails
	 */
	private static Term rewrite(Term source, RuleTrs original, Position position) {
		Term redex = source.get(position);
		if (redex == null) return null;
		RuleTrs rule = original.deepCopy();
		Substitution substitution = new Substitution();
		if (!rule.getLeft().isMoreGeneralThan(redex, substitution)) return null;
		return source.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Detects unsupported groundness, depth or size without recursive traversal or
	 * rendering. Shared subterms count once per occurrence, bounding later work.
	 *
	 * @param term the candidate term
	 * @return true if the term is absent, nonground, oversized, or checking is interrupted
	 */
	private boolean isUnsupported(Term term) {
		if (term == null) return true;
		ArrayDeque<TermAtDepth> terms = new ArrayDeque<>();
		terms.add(new TermAtDepth(term, 0));
		int size = 0;
		while (!terms.isEmpty()) {
			TermAtDepth current = terms.removeLast();
			if (++size > this.limits.maxTermSize() || current.depth() > this.limits.maxTermDepth() ||
					current.term().isVariable() || Thread.currentThread().isInterrupted()) return true;
			int arity = current.term().getRootSymbol().getArity();
			if (arity > this.limits.maxTermSize() - size - terms.size()) return true;
			for (int i = 0; i < arity; i++)
				terms.add(new TermAtDepth(current.term().get(i), current.depth() + 1));
		}
		return false;
	}

	/**
	 * Checks the attempt budget and interruption without clearing the flag.
	 *
	 * @return true if another match may be attempted
	 */
	private boolean canContinue() {
		return this.attempts < this.limits.maxAttempts() && !Thread.currentThread().isInterrupted();
	}

	/**
	 * Explicit extraction bounds, also used by deterministic boundary tests.
	 *
	 * @param maxDepth maximum rewrite depth, including the stem
	 * @param maxStates maximum retained distinct terms, including the start
	 * @param maxAttempts maximum rule/position matching attempts
	 * @param maxTermDepth maximum term depth, with constants at depth zero
	 * @param maxTermSize maximum expanded number of term nodes
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	record Limits(int maxDepth, int maxStates, int maxAttempts, int maxTermDepth, int maxTermSize) {
		/**
		 * Rejects nonpositive bounds.
		 *
		 * @param maxDepth maximum rewrite depth
		 * @param maxStates maximum retained distinct terms
		 * @param maxAttempts maximum matching attempts
		 * @param maxTermDepth maximum term depth
		 * @param maxTermSize maximum expanded term size
		 * @throws IllegalArgumentException if a bound is not positive
		 */
		Limits {
			if (maxDepth < 1 || maxStates < 1 || maxAttempts < 1 || maxTermDepth < 1 || maxTermSize < 1)
				throw new IllegalArgumentException("Extraction bounds must be positive");
		}
	}

	/**
	 * Original rule and its number in the export input.
	 *
	 * @param rule the original rule object
	 * @param number its one-based input number
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record InputRule(RuleTrs rule, int number) {}

	/**
	 * Search node retaining the exact predecessor, rule and position.
	 *
	 * @param term the reached ground term
	 * @param parent the predecessor, or null at the start
	 * @param rule the applied rule, or null at the start
	 * @param position the rewrite position, or null at the start
	 * @param depth the rewrite depth from the accepted term
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Node(Term term, Node parent, InputRule rule, Position position, int depth) {}

	/**
	 * Entry in the iterative structural-bound check.
	 *
	 * @param term the subterm
	 * @param depth its depth from the root
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record TermAtDepth(Term term, int depth) {}
}
