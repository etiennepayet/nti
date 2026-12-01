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

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.IdentityHashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.UnfoldedRuleTrs;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Immutable provenance of an ordinary unfolded rule. Its original-rule
 * derivation ends in a context whose hole, at {@code focus}, contains the
 * unmarked right-hand side. Dependency-pair projections contribute to this
 * position. Concatenations share their operands; flattening is iterative.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class UnfoldingDerivation {
	private final RuleTrs original;
	private final UnfoldingDerivation first;
	private final UnfoldingDerivation second;
	private final Position secondPrefix;
	private final Position focus;

	/**
	 * Builds either an input-rule leaf or a concatenation node.
	 *
	 * @param original the input rule for a leaf, otherwise {@code null}
	 * @param first the first derivation, or {@code null} for a leaf or lifted node
	 * @param second the second derivation for a concatenation, otherwise {@code null}
	 * @param secondPrefix the position lifting the second derivation
	 * @param focus the position of the resulting right-hand side
	 */
	private UnfoldingDerivation(RuleTrs original, UnfoldingDerivation first,
			UnfoldingDerivation second, Position secondPrefix, Position focus) {
		this.original = original;
		this.first = first;
		this.second = second;
		this.secondPrefix = secondPrefix;
		this.focus = focus;
	}

	/**
	 * Records an original rule and an optional dependency-pair projection.
	 *
	 * @param rule the input rule or its copy
	 * @param projection the selected position in its right-hand side
	 * @return the one-step derivation with the specified focus
	 */
	public static UnfoldingDerivation input(RuleTrs rule, Position projection) {
		return new UnfoldingDerivation(rule.getOriginalRule(), null, null,
				new Position(), projection);
	}

	/**
	 * Obtains existing provenance, or a root step for a plain input-rule copy.
	 * Missing provenance on an unfolded rule is never replaced by a leaf.
	 *
	 * @param rule the rule to represent
	 * @return its derivation, or {@code null} for unsupported unfolded rules
	 */
	public static UnfoldingDerivation of(RuleTrs rule) {
		if (rule instanceof UnfoldedRuleTrs || rule.getDerivation() != null)
			return rule.getDerivation();
		return input(rule, new Position());
	}

	/**
	 * Composes two dependency-pair derivations, retaining both contexts.
	 *
	 * @param first the first derivation, possibly unavailable
	 * @param second the second derivation, possibly unavailable
	 * @return the composed derivation, or {@code null} if either is unavailable
	 */
	public static UnfoldingDerivation compose(
			UnfoldingDerivation first, UnfoldingDerivation second) {
		return first == null || second == null ? null : new UnfoldingDerivation(
				null, first, second, first.focus, first.focus.append(second.focus));
	}

	/**
	 * Appends an ordinary rewrite at a position of the focused right-hand side.
	 *
	 * @param derivation the derivation being unfolded, possibly unavailable
	 * @param rule the ordinary rule used for unfolding
	 * @param position the position in the unfolded right-hand side
	 * @return the extended derivation, or {@code null} if unsupported
	 */
	public static UnfoldingDerivation forward(
			UnfoldingDerivation derivation, RuleTrs rule, Position position) {
		UnfoldingDerivation step = of(rule);
		if (derivation == null || step == null || !step.focus.isEmpty()) return null;
		return new UnfoldingDerivation(null, derivation, step,
				derivation.focus.append(position), derivation.focus);
	}

	/**
	 * Prepends an ordinary rewrite at a position of the new left-hand side.
	 *
	 * @param derivation the derivation being unfolded, possibly unavailable
	 * @param rule the ordinary rule used for backward unfolding
	 * @param position the position of the prepended rewrite
	 * @return the extended derivation, or {@code null} if unsupported
	 */
	public static UnfoldingDerivation backward(
			UnfoldingDerivation derivation, RuleTrs rule, Position position) {
		UnfoldingDerivation step = of(rule);
		if (derivation == null || step == null || !step.focus.isEmpty()) return null;
		// Lift the whole prepended step, not the subsequent derivation.
		UnfoldingDerivation lifted = new UnfoldingDerivation(
				null, null, step, position, new Position());
		return new UnfoldingDerivation(null, lifted, derivation,
				new Position(), derivation.focus);
	}

	/**
	 * Exports only after symbolic replay establishes start ->+ C[start sigma].
	 * Closure under substitution and contexts then justifies every repetition,
	 * rather than relying on a finite sample of concrete passes. Unknown input
	 * rules, extra RHS variables and failed matches leave export unavailable.
	 *
	 * @param trs the original TRS providing the rule numbering
	 * @param looping the looping term certified by the unfolding argument
	 * @param loopPosition the recursive position within the unfolded RHS
	 * @return the verified witness, or an empty optional if reconstruction fails
	 */
	public Optional<DerivationWitness> witness(Trs trs, Term looping, Position loopPosition) {
		Term start = looping.deepCopy().toFunction();
		Optional<Replay> replay = replay(trs, start);
		if (replay.isEmpty()) return Optional.empty();
		Position prefix = this.focus.append(loopPosition);
		Term recursive = subterm(replay.get().end(), prefix);
		if (recursive == null || !start.isMoreGeneralThan(recursive, new Substitution()))
			return Optional.empty();
		return Optional.of(DerivationWitness.rewritingLoop(
				start.toString(), replay.get().actions(), WitnessAction.formatPosition(prefix)));
	}

	/**
	 * Checks a finite chain by symbolic replay, including variable sharing
	 * between its endpoints. The focused result must equal the supplied RHS;
	 * merely reaching an instance would not justify all recurrent-pair uses.
	 *
	 * @param trs the original TRS providing the rule numbering
	 * @param left the chain's possibly specialized left-hand side
	 * @param right the corresponding right-hand side
	 * @return the precise actions, or an empty optional if replay fails
	 */
	Optional<List<WitnessAction>> chain(Trs trs, Term left, Term right) {
		Map<Term, Term> copies = new HashMap<>();
		Term start = left.deepCopy(copies).toFunction();
		Term expected = right.deepCopy(copies).toFunction();
		return replay(trs, start).filter(result -> {
			Term actual = subterm(result.end(), this.focus);
			return actual != null && actual.deepEquals(expected);
		}).map(Replay::actions);
	}

	/**
	 * Indicates whether the focused result is below a discarded context.
	 *
	 * @return whether successive uses of this chain move the focus downwards
	 */
	boolean hasContext() {
		return !this.focus.isEmpty();
	}

	/**
	 * Replays the precise original-rule actions on a proof-owned starting term.
	 * Matching uses fresh rule variables and never specializes the starting term.
	 *
	 * @param trs the original TRS providing the rule numbering
	 * @param start an independently copied, unmarked starting term
	 * @return the result and actions, or an empty optional for invalid provenance
	 */
	private Optional<Replay> replay(Trs trs, Term start) {
		Map<RuleTrs, Integer> numbers = new IdentityHashMap<>();
		int number = 1;
		for (RuleTrs rule : trs) numbers.putIfAbsent(rule, number++);
		List<WitnessAction> actions = new ArrayList<>();
		Term current = start;
		for (Step step : steps()) {
			Integer ruleNumber = numbers.get(step.rule());
			if (ruleNumber == null || step.rule().isGeneralized()) return Optional.empty();
			RuleTrs rule = step.rule().deepCopy();
			Term redex = subterm(current, step.position());
			Substitution substitution = new Substitution();
			if (redex == null || !rule.getLeft().isMoreGeneralThan(redex, substitution))
				return Optional.empty();
			current = current.replace(step.position(), rule.getRight().apply(substitution));
			actions.add(WitnessAction.at(ruleNumber, step.position()));
		}
		return actions.isEmpty() ? Optional.empty() :
				Optional.of(new Replay(current, List.copyOf(actions)));
	}

	/**
	 * The symbolic result of a successfully replayed derivation.
	 *
	 * @param end the resulting term, including discarded dependency-pair contexts
	 * @param actions the immutable sequence of precise original-rule actions
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Replay(Term end, List<WitnessAction> actions) {}

	/**
	 * Expands the provenance without recursive calls on its depth.
	 *
	 * @return the original rules and their precise positions in execution order
	 */
	private List<Step> steps() {
		List<Step> result = new ArrayList<>();
		ArrayDeque<Pending> pending = new ArrayDeque<>();
		pending.push(new Pending(this, new Position()));
		while (!pending.isEmpty()) {
			Pending next = pending.pop();
			UnfoldingDerivation node = next.derivation();
			if (node.original != null) result.add(new Step(node.original, next.prefix()));
			else {
				pending.push(new Pending(node.second, next.prefix().append(node.secondPrefix)));
				if (node.first != null) pending.push(new Pending(node.first, next.prefix()));
			}
		}
		return result;
	}

	/**
	 * Reads a position safely even if it is absent from a reconstructed term.
	 *
	 * @param term the term to inspect
	 * @param position the internal zero-based position
	 * @return the subterm, or {@code null} if the position is absent
	 */
	private static Term subterm(Term term, Position position) {
		Term current = term;
		for (Integer index : position) {
			if (current.isVariable() || index < 0 || index >= current.getRootSymbol().getArity())
				return null;
			current = current.get(index);
		}
		return current;
	}

	/**
	 * An original-rule rewrite at a precise position.
	 *
	 * @param rule the original rule
	 * @param position the rewrite position
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Step(RuleTrs rule, Position position) {}

	/**
	 * A provenance node waiting to be expanded under a position prefix.
	 *
	 * @param derivation the node to expand
	 * @param prefix the position lifting every action in the node
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Pending(UnfoldingDerivation derivation, Position prefix) {}
}
