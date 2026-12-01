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

import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.UnfoldedRuleLp;
import fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport;
import fr.univreunion.nti.program.lp.patternunfolding.patternproducer.CorrectPatternRuleLpProducer;
import fr.univreunion.nti.program.witness.OriginalLpRules;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.PatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Immutable recipe for a symbolic LP derivation. No substituted terms or
 * cached unifiers are trusted: export rebuilds each producer and each chosen
 * unfolding unifier from fresh original clauses. A Proposition 2 fact denotes
 * zero or more recursive steps followed by its original closing fact.
 * Weakening and substitution restrict its instances but preserve that language.
 *
 * <p>Finite composition preserves concatenation of these languages. A fact
 * premise must be complete; projection is allowed only at the continued call.
 * Consequently every represented macro instance has a leftmost derivation in
 * the recorded language, including all shared substitutions and pending suffixes.
 * The final special-rule certificate, not finite replay, supplies infinitude.</p>
 *
 * <p>Recipes are shared in constant time during search and bounded to depth
 * 128 and 4096 nodes, counting repeated occurrences. Unavailable ancestry stays
 * unavailable. These limits do not alter the generated pattern rules.</p>
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class PatternRuleLpDerivation {

	/** Construction operations retained for independent reconstruction. */
	private enum Kind {
		/** Starts unfolding an original clause. */
		START,
		/** Lifts an original fact. */
		FACT,
		/** Builds a parameterized fact using Proposition 2. */
		PROPOSITION_2,
		/** Builds a parameterized fact using a single context shift. */
		CONTEXT_SHIFT,
		/** Resolves the next prefix atom with a complete fact. */
		RESOLVE_FACT,
		/** Projects the next unresolved atom, leaving a pending suffix. */
		PROJECT,
		/** Continues unfolding with a non-fact rule. */
		CONTINUE,
		/** Completes a fact after resolving the entire body. */
		FINISH
	}

	/** Operation represented by this recipe node. */
	private final Kind kind;
	/** Original clause for a leaf, or null for a composition node. */
	private final RuleLp source;
	/** Original recursive clause for a parameterized fact, or null otherwise. */
	private final RuleLp recursive;
	/** Recipe for the preceding prefix, or null for a leaf. */
	private final PatternRuleLpDerivation first;
	/** Recipe for the fact or continuation premise, or null when unnecessary. */
	private final PatternRuleLpDerivation second;
	/** Zero-based selected body position, or zero when unused. */
	private final int index;
	/** Zero-based selected unifier position, or zero when unused. */
	private final int choice;
	/** Maximum recipe depth, including this node. */
	private final int height;
	/** Node count, counting shared premises at every occurrence. */
	private final int nodes;
	/** Whether this recipe contains a parameterized fact producer. */
	private final boolean pumping;

	/**
	 * Builds a node and computes its structural bounds without traversing its premises.
	 *
	 * @param kind the construction operation
	 * @param source the original leaf clause, or null for a composition
	 * @param recursive the original recursive clause, or null when unused
	 * @param first the preceding prefix recipe, or null for a leaf
	 * @param second the premise recipe, or null when unused
	 * @param index the selected body position, or zero when unused
	 * @param choice the selected unifier position, or zero when unused
	 */
	private PatternRuleLpDerivation(Kind kind, RuleLp source, RuleLp recursive,
			PatternRuleLpDerivation first, PatternRuleLpDerivation second, int index, int choice) {
		this.kind = kind;
		this.source = source;
		this.recursive = recursive;
		this.first = first;
		this.second = second;
		this.index = index;
		this.choice = choice;
		this.height = 1 + Math.max(first == null ? 0 : first.height, second == null ? 0 : second.height);
		this.nodes = 1 + (first == null ? 0 : first.nodes) + (second == null ? 0 : second.nodes);
		this.pumping = kind == Kind.PROPOSITION_2 || kind == Kind.CONTEXT_SHIFT ||
				first != null && first.pumping || second != null && second.pumping;
	}

	/**
	 * Records leaf identities without accepting already unfolded clauses.
	 *
	 * @param kind the leaf operation
	 * @param source the original source or closing clause
	 * @param recursive the original recursive clause, or null for a non-pumping leaf
	 * @return the leaf recipe, or null if a required identity is missing or unfolded
	 */
	private static PatternRuleLpDerivation leaf(Kind kind, RuleLp source, RuleLp recursive) {
		if (source == null || source instanceof UnfoldedRuleLp || recursive instanceof UnfoldedRuleLp ||
				(kind == Kind.PROPOSITION_2 || kind == Kind.CONTEXT_SHIFT) && recursive == null) return null;
		return new PatternRuleLpDerivation(kind, source, recursive, null, null, 0, 0);
	}

	/**
	 * Starts a recipe before resolving any body atom.
	 *
	 * @param source the original clause to unfold
	 * @return the initial recipe, or null if the source is missing or unfolded
	 */
	static PatternRuleLpDerivation start(RuleLp source) { return leaf(Kind.START, source, null); }

	/**
	 * Records an original fact whose shape is checked during reconstruction.
	 *
	 * @param source the original fact
	 * @return the fact recipe, or null if the source is missing or unfolded
	 */
	static PatternRuleLpDerivation originalFact(RuleLp source) { return leaf(Kind.FACT, source, null); }

	/**
	 * Records a candidate Proposition 2 fact producer.
	 *
	 * @param closing the original closing fact
	 * @param recursive the original recursive binary clause
	 * @return the producer recipe, or null if either identity is missing or unfolded
	 */
	static PatternRuleLpDerivation proposition2(RuleLp closing, RuleLp recursive) {
		return leaf(Kind.PROPOSITION_2, closing, recursive);
	}

	/**
	 * Records a candidate single context-shift fact producer.
	 *
	 * @param closing the original closing fact
	 * @param recursive the original recursive binary clause
	 * @return the producer recipe, or null if either identity is missing or unfolded
	 */
	static PatternRuleLpDerivation contextShift(RuleLp closing, RuleLp recursive) {
		return leaf(Kind.CONTEXT_SHIFT, closing, recursive);
	}

	/**
	 * Builds a bounded composition node, preserving unavailable ancestry.
	 *
	 * @param kind the composition operation
	 * @param first the preceding prefix recipe
	 * @param second the premise recipe, or null when unused
	 * @param index the selected body position, or zero when unused
	 * @param choice the selected unifier position, or zero when unused
	 * @return the node, or null if ancestry, indices or structural bounds are invalid
	 */
	private static PatternRuleLpDerivation node(Kind kind, PatternRuleLpDerivation first,
			PatternRuleLpDerivation second, int index, int choice) {
		if (first == null || choice < 0 || index < 0) return null;
		PatternRuleLpDerivation result = new PatternRuleLpDerivation(kind, null, null, first, second, index, choice);
		return result.height <= 128 && result.nodes <= 4096 ? result : null;
	}

	/**
	 * Appends the complete resolution of the next prefix atom.
	 *
	 * @param prefix the preceding prefix recipe
	 * @param fact the recipe of the resolving fact
	 * @param index the zero-based body position
	 * @param choice the zero-based unifier position
	 * @return the extended recipe, or null if a premise or a bound is unavailable
	 */
	static PatternRuleLpDerivation resolveFact(PatternRuleLpDerivation prefix,
			PatternRuleLpDerivation fact, int index, int choice) {
		return fact == null ? null : node(Kind.RESOLVE_FACT, prefix, fact, index, choice);
	}

	/**
	 * Records projection onto the next unresolved atom.
	 *
	 * @param prefix the preceding prefix recipe
	 * @param index the zero-based selected body position
	 * @return the projection recipe, or null if the prefix, index or bounds are invalid
	 */
	static PatternRuleLpDerivation project(PatternRuleLpDerivation prefix, int index) {
		return node(Kind.PROJECT, prefix, null, index, 0);
	}

	/**
	 * Records composition with a non-fact continuation.
	 *
	 * @param prefix the preceding prefix recipe
	 * @param continuation the recipe of the continuing rule
	 * @param index the zero-based selected body position
	 * @param choice the zero-based unifier position
	 * @return the composition recipe, or null if a premise, index or bound is invalid
	 */
	static PatternRuleLpDerivation continueWith(PatternRuleLpDerivation prefix,
			PatternRuleLpDerivation continuation, int index, int choice) {
		return continuation == null ? null : node(Kind.CONTINUE, prefix, continuation, index, choice);
	}

	/**
	 * Records completion of a fact, subject to reconstruction of its entire body.
	 *
	 * @param prefix the recipe resolving the body
	 * @return the completion recipe, or null if the prefix or bounds are unavailable
	 */
	static PatternRuleLpDerivation finish(PatternRuleLpDerivation prefix) {
		return node(Kind.FINISH, prefix, null, 0, 0);
	}

	/**
	 * Checks whether the recipe includes a parameterized fact producer.
	 *
	 * @return true if a Proposition 2 or context-shift producer occurs
	 */
	boolean pumping() { return this.pumping; }

	/**
	 * One original event, optionally repeated zero or more times.
	 *
	 * @param step the original clause action or internal scope annotation
	 * @param repeated whether the event represents a recursive repetition phase
	 */
	record Part(LpDerivationStep step, boolean repeated) {
		/**
		 * Records an event executed exactly once in the certified derivation.
		 *
		 * @param step the event to retain
		 * @return the fixed trace part
		 */
		static Part once(LpDerivationStep step) { return new Part(step, false); }
		/**
		 * Records one application of an original clause.
		 *
		 * @param source the original clause
		 * @return the fixed clause action
		 */
		static Part clause(RuleLp source) { return once(new LpDerivationStep.Clause(source)); }
	}

	/**
	 * A complete, independently reconstructed rule and its derivation language.
	 *
	 * @param rule the reconstructed non-fact rule
	 * @param trace the immutable symbolic trace over original clauses
	 */
	record Checked(PatternRuleLp rule, List<Part> trace) {}

	/**
	 * Intermediate substitution with exactly the preceding body atoms resolved.
	 *
	 * @param source a fresh copy of the clause being unfolded
	 * @param substitution the accumulated pattern substitution
	 * @param resolved the number of consecutive resolved body atoms
	 */
	private record Prefix(RuleLp source, PatternSubstitution substitution, int resolved) {}
	/**
	 * Reconstruction result for either a complete rule or an unfinished prefix.
	 *
	 * @param rule the complete rule, or null for an unfinished prefix
	 * @param prefix the unfinished prefix, or null for a complete rule
	 * @param trace the symbolic trace accumulated by the reconstruction
	 */
	private record Built(PatternRuleLp rule, Prefix prefix, List<Part> trace) {}

	/**
	 * Reconstructs a complete non-fact rule from the original program.
	 *
	 * @param original the input program providing clause identities
	 * @return the checked rule and its symbolic trace
	 * @throws LpPatternWitnessTerms.Unavailable if reconstruction fails, exceeds
	 * a bound, is interrupted or does not produce a complete non-fact rule
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	Checked reconstruct(Lp original) {
		Built built = rebuild(original);
		if (built.rule == null || built.rule.isFact()) throw new LpPatternWitnessTerms.Unavailable();
		return new Checked(built.rule, built.trace);
	}

	/**
	 * Recomputes every premise; neither retained endpoints nor unifiers are inputs.
	 *
	 * @param original the input program providing clause identities
	 * @return the rebuilt rule or prefix and its symbolic trace
	 * @throws LpPatternWitnessTerms.Unavailable if a premise, operation or bound
	 * is invalid, or reconstruction is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	private Built rebuild(Lp original) {
		if (Thread.currentThread().isInterrupted()) throw new LpPatternWitnessTerms.Unavailable();
		if (this.source != null) return rebuildLeaf(original);
		Built parent = this.first.rebuild(original);
		Prefix prefix = parent.prefix;
		if (prefix == null) throw new LpPatternWitnessTerms.Unavailable();
		List<Part> trace = new ArrayList<>(parent.trace);
		if (this.kind == Kind.FINISH) {
			if (prefix.resolved != prefix.source.getBodyLength()) throw new LpPatternWitnessTerms.Unavailable();
			return complete(fact(prefix.source, prefix.substitution), trace);
		}
		if (this.index != prefix.resolved || this.index >= prefix.source.getBodyLength())
			throw new LpPatternWitnessTerms.Unavailable();
		if (this.kind == Kind.PROJECT) {
			defer(trace, prefix.source.getBodyLength() - this.index - 1);
			return complete(binary(prefix.source, prefix.substitution,
					prefix.source.getBody(this.index), prefix.substitution), trace);
		}
		return rebuildResolution(original, prefix, trace);
	}

	/**
	 * Reconstructs the selected unifier and applies a fact or continuation premise.
	 * The caller has checked that the selected position immediately follows the
	 * resolved prefix. The supplied trace is extended in place.
	 *
	 * @param original the input program providing clause identities
	 * @param prefix the reconstructed preceding prefix
	 * @param trace the mutable trace of that prefix
	 * @return the extended prefix or completed continuation with its trace
	 * @throws LpPatternWitnessTerms.Unavailable if the premise, unifier, operation
	 * or bounds are invalid, or reconstruction is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	private Built rebuildResolution(Lp original, Prefix prefix, List<Part> trace) {
		Built premise = this.second.rebuild(original);
		if (premise.rule == null) throw new LpPatternWitnessTerms.Unavailable();
		PatternRuleLp fresh = premise.rule.deepCopy();
		SimplePatternTerm selected = SimplePatternTerm.tryBuild(prefix.source.getBody(this.index), prefix.substitution);
		LpPatternWitnessTerms.checkPattern(selected);
		List<PatternSubstitution> unifiers = new ArrayList<>(selected.unifyWith(fresh));
		if (this.choice >= unifiers.size()) throw new LpPatternWitnessTerms.Unavailable();
		PatternSubstitution unifier = unifiers.get(this.choice);
		LpPatternWitnessTerms.checkSubstitution(unifier);
		PatternSubstitution composed = prefix.substitution.composeWith(unifier);
		LpPatternWitnessTerms.checkSubstitution(composed);
		if (this.kind == Kind.RESOLVE_FACT) {
			if (!fresh.isFact()) throw new LpPatternWitnessTerms.Unavailable();
			trace.add(Part.once(LpDerivationStep.Boundary.BEGIN_FACT));
			trace.addAll(premise.trace);
			trace.add(Part.once(LpDerivationStep.Boundary.END_FACT));
			checkTrace(trace);
			return new Built(null, new Prefix(prefix.source, composed, this.index + 1), trace);
		}
		if (this.kind != Kind.CONTINUE || fresh.isFact()) throw new LpPatternWitnessTerms.Unavailable();
		PatternSubstitution right = fresh.getRight().getPatternSubstitution().composeWith(composed);
		LpPatternWitnessTerms.checkSubstitution(right);
		defer(trace, prefix.source.getBodyLength() - this.index - 1);
		trace.addAll(premise.trace);
		return complete(binary(prefix.source, composed, (Function) fresh.getRight().getBaseTerm(), right), trace);
	}

	/**
	 * Rebuilds a leaf from fresh original clauses, rechecking its producer criterion.
	 *
	 * @param original the input program providing clause identities
	 * @return the initial prefix or complete fact and its symbolic trace
	 * @throws LpPatternWitnessTerms.Unavailable if the clauses, producer or bounds
	 * are unsupported, or checking is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	private Built rebuildLeaf(Lp original) {
		RuleLp fresh = checkedCopy(this.source, original);
		if (this.kind == Kind.START)
			return new Built(null, new Prefix(fresh, SimplePatternSubstitution.empty(), 0), List.of(Part.clause(this.source)));
		if (!fresh.isFact()) throw new LpPatternWitnessTerms.Unavailable();
		if (this.kind == Kind.FACT)
			return complete(PatternRuleLp.tryBuildFact(SimplePatternTerm.of(fresh.getHead()), 0), List.of(Part.clause(this.source)));
		RuleLp recursiveCopy = checkedCopy(this.recursive, original);
		if (!recursiveCopy.isBinary()) throw new LpPatternWitnessTerms.Unavailable();
		PatternRuleLp produced = this.kind == Kind.CONTEXT_SHIFT ?
				CorrectPatternRuleLpProducer.tryBuildPatternFactFromContextShift(fresh, recursiveCopy) :
				CorrectPatternRuleLpProducer.tryBuildPatternFactWithProp2Iclp25(fresh, recursiveCopy);
		return complete(produced, List.of(new Part(new LpDerivationStep.Clause(this.recursive), true), Part.clause(this.source)));
	}

	/**
	 * Checks original identities and complete clause size before copying.
	 *
	 * @param source the retained original clause
	 * @param original the input program containing that clause
	 * @return a fresh clause preserving variable sharing between head and body
	 * @throws LpPatternWitnessTerms.Unavailable if the clause is missing, unfolded,
	 * unsupported or too large, or checking is interrupted
	 * @throws IllegalArgumentException if the clause is absent from the input
	 */
	private static RuleLp checkedCopy(RuleLp source, Lp original) {
		if (source == null || source instanceof UnfoldedRuleLp) throw new LpPatternWitnessTerms.Unavailable();
		OriginalLpRules.numberOf(original, source);
		List<Term> terms = new ArrayList<>();
		terms.add(source.getHead());
		if (source.getBodyLength() > 4096) throw new LpPatternWitnessTerms.Unavailable();
		for (int i = 0; i < source.getBodyLength(); i++) terms.add(source.getBody(i));
		LpPatternWitnessTerms.checkAll(terms);
		for (Term term : terms)
			if (!LpWitnessSupport.bounded(term)) throw new LpPatternWitnessTerms.Unavailable();
		Map<Term, Term> copies = new HashMap<>();
		Function head = (Function) source.getHead().deepCopy(copies);
		Function[] body = new Function[source.getBodyLength()];
		for (int i = 0; i < body.length; i++) body[i] = (Function) source.getBody(i).deepCopy(copies);
		return new RuleLp(head, body);
	}

	/**
	 * Builds a fact from fresh copies of a resolved clause head and its substitution.
	 *
	 * @param source the clause whose body has been completely resolved
	 * @param substitution the accumulated pattern substitution
	 * @return the resulting fact, or null if the pattern factory rejects it
	 */
	private static PatternRuleLp fact(RuleLp source, PatternSubstitution substitution) {
		Map<Term, Term> copies = new HashMap<>();
		return PatternRuleLp.tryBuildFact((Function) source.getHead().deepCopy(copies), substitution.deepCopy(copies), 0);
	}

	/**
	 * Builds and analyzes a binary rule while preserving sharing in its fresh copies.
	 *
	 * @param source the clause supplying the original head
	 * @param left the head's accumulated pattern substitution
	 * @param body the continued atom's base term
	 * @param right the continued atom's pattern substitution
	 * @return the resulting rule, or null if the pattern factory rejects it
	 */
	private static PatternRuleLp binary(RuleLp source, PatternSubstitution left, Function body, PatternSubstitution right) {
		Map<Term, Term> copies = new HashMap<>();
		return PatternRuleLp.tryBuild((Function) source.getHead().deepCopy(copies), left.deepCopy(copies),
				(Function) body.deepCopy(copies), right.deepCopy(copies), 0);
	}

	/**
	 * Checks a completed rule and freezes its bounded trace.
	 *
	 * @param rule the candidate reconstructed rule
	 * @param trace the accumulated symbolic trace
	 * @return the complete reconstruction with an immutable trace
	 * @throws LpPatternWitnessTerms.Unavailable if the rule is missing, unsupported
	 * or too large, the trace exceeds its bounds, or checking is interrupted
	 */
	private static Built complete(PatternRuleLp rule, List<Part> trace) {
		if (rule == null) throw new LpPatternWitnessTerms.Unavailable();
		LpPatternWitnessTerms.checkPattern(rule.getLeft());
		if (!rule.isFact()) LpPatternWitnessTerms.checkPattern(rule.getRight());
		checkTrace(trace);
		return new Built(rule, null, List.copyOf(trace));
	}

	/**
	 * Annotates a nonempty pending suffix without emitting an original clause action.
	 *
	 * @param trace the mutable trace to extend
	 * @param suffix the number of pending atoms; nonpositive values add nothing
	 */
	private static void defer(List<Part> trace, int suffix) {
		if (suffix > 0) trace.add(Part.once(new LpDerivationStep.DeferSuffix(suffix)));
	}

	/**
	 * Enforces the bounds on original actions and internal annotations.
	 *
	 * @param trace the symbolic trace to check
	 * @throws LpPatternWitnessTerms.Unavailable if the trace exceeds 4096 clause
	 * actions or 12,288 total events
	 */
	private static void checkTrace(List<Part> trace) {
		if (trace.size() > 12288 || trace.stream().filter(p -> p.step instanceof LpDerivationStep.Clause).count() > 4096)
			throw new LpPatternWitnessTerms.Unavailable();
	}
}
