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
import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport;
import fr.univreunion.nti.program.lp.patternunfolding.PatternRuleLpDerivation.Part;
import fr.univreunion.nti.program.pattern.SpecialRuleCertificate;
import fr.univreunion.nti.program.pattern.UnaryLinearCertificate;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.OriginalLpRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Exports symbolic LP recipes whose language is a concatenation of fixed
 * segments and single-clause repetitions. Each fixed segment is executed once
 * per pass and each repeated segment some finite nonnegative number of times.
 * The JSON permits additional choices, which is sound because validity is
 * existential. A nonempty initial fixed segment guarantees progress.
 *
 * <p>Reconstruction proves the derivation language for all represented
 * instances. A freshly computed special-rule or direct unary affine certificate
 * proves infinite chaining. Two-parameter recipes may be restricted to their
 * common-index diagonal, provided a fresh unary analysis certifies that subfamily
 * from the claimed starting query. Reconstruction precedes this restriction,
 * preserving complete fact scopes and variable sharing. The bounded search
 * for a concrete first pass is only an extra applicability check, never an
 * induction argument.</p>
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
final class ParameterizedLpWitness {
	/** Prevents instantiation of this utility class. */
	private ParameterizedLpWitness() {}

	/**
	 * Reconstructs and validates a parameterized proof before exporting its trace.
	 *
	 * @param candidate the retained pattern rule and its candidate provenance
	 * @param original the input program providing original clause identities
	 * @param mode the claimed nonterminating mode
	 * @param query the claimed starting query
	 * @return the verified leftmost witness, or empty if the proof is unsupported,
	 * reconstruction fails, a bound is exceeded or extraction is interrupted
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	static Optional<DerivationWitness> extract(PatternRuleLp candidate, Lp original, Mode mode, Function query) {
		if (candidate.derivation() == null || !candidate.derivation().pumping() || candidate.isFact() ||
				!LpWitnessSupport.bounded(query) || LpWitnessSupport.incompatibleMode(original.getMode(), mode, query))
			return Optional.empty();
		try {
			LpPatternWitnessTerms.checkPattern(candidate.getLeft());
			LpPatternWitnessTerms.checkPattern(candidate.getRight());
			var checked = candidate.derivation().reconstruct(original);
			PatternRuleLp fresh = checked.rule();
			Substitution renaming = new Substitution();
			if (!fresh.getLeft().getUpsilon().isVariantOf(candidate.getLeft().getUpsilon(), renaming) ||
					!fresh.getRight().getUpsilon().isVariantOf(candidate.getRight().getUpsilon(), renaming) ||
					!certifiesContinuation(candidate, fresh, query)) return Optional.empty();
			List<List<WitnessAction>> blocks = blocks(checked.trace(), original);
			if (blocks == null || !firstPass(checked.trace(), query)) return Optional.empty();
			return Optional.of(new DerivationWitness(DerivationWitness.Strategy.LEFTMOST,
					query.toString(), List.of(), blocks, "root"));
		} catch (LpPatternWitnessTerms.Unavailable | ArithmeticException unavailable) {
			return Optional.empty();
		}
	}

	/**
	 * Checks the retained starting query against reconstruction, then certifies
	 * either the unary family or a freshly analyzed common-index diagonal.
	 * A multivariate certificate is never treated as evidence for the diagonal.
	 *
	 * @param candidate the retained rule and proposed analysis
	 * @param fresh the independently reconstructed rule, private to extraction
	 * @param query the claimed starting query
	 * @return true if a supported certificate proves infinite continuation from query
	 * @throws LpPatternWitnessTerms.Unavailable if diagonal bounds fail
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static boolean certifiesContinuation(PatternRuleLp candidate, PatternRuleLp fresh, Function query) {
		if (candidate.getAlpha() != fresh.getAlpha() || !hasQuery(candidate, query) || !hasQuery(fresh, query))
			return false;
		if (fresh.getLeft().getArity() > 1 || fresh.getRight().getArity() > 1) {
			SimplePatternTerm left = LpPatternWitnessTerms.diagonal(fresh.getLeft());
			SimplePatternTerm right = LpPatternWitnessTerms.diagonal(fresh.getRight());
			PatternRuleLp diagonal = left == null || right == null ? null : PatternRuleLp.tryBuild(left, right, 0);
			return diagonal != null && hasQuery(diagonal, query) && supportedCertificate(diagonal);
		}
		return sameSpecialCertificate(candidate, fresh) ||
				fresh.getNonTerminationCertificate().orElse(null) instanceof UnaryLinearCertificate linear &&
				candidate.getNonTerminationCertificate().filter(linear::equals).isPresent() &&
				linear.validates(fresh.getLeft(), fresh.getRight());
	}

	/**
	 * Checks the bounded ground query produced by a fresh or retained analysis.
	 *
	 * @param pattern the analyzed pattern
	 * @param query the claimed starting query
	 * @return true if the analysis supplies that query up to variable renaming
	 */
	private static boolean hasQuery(PatternRuleLp pattern, Function query) {
		return LpWitnessSupport.bounded(pattern.getNonTerminatingTerm()) &&
				pattern.getNonTerminatingTerm().isVariantOf(query);
	}

	/**
	 * Accepts a freshly computed special-rule certificate or independently
	 * validates a direct unary affine continuation on the reconstructed sides.
	 * Natural affine maps preserve all nonnegative parameters, including zero;
	 * the initial fixed trace segment guarantees progress at every pass.
	 *
	 * @param fresh the freshly analyzed unary diagonal
	 * @return true if its certificate supplies a supported infinite continuation
	 */
	private static boolean supportedCertificate(PatternRuleLp fresh) {
		return switch (fresh.getNonTerminationCertificate().orElse(null)) {
			case SpecialRuleCertificate ignored -> true;
			case UnaryLinearCertificate linear -> linear.validates(fresh.getLeft(), fresh.getRight());
			case null -> false;
		};
	}

	/**
	 * Compares the retained certificate with the reconstructed rule's fresh analysis,
	 * including any refactoring performed during that analysis.
	 *
	 * @param candidate the retained rule and certificate
	 * @param fresh the independently reconstructed and analyzed rule
	 * @return true if both special-rule certificates agree on coefficients;
	 * the caller separately checks the threshold and starting query
	 */
	private static boolean sameSpecialCertificate(PatternRuleLp candidate, PatternRuleLp fresh) {
		SpecialRuleCertificate retained = candidate.getSpecialRuleCertificate().orElse(null);
		SpecialRuleCertificate verified = fresh.getSpecialRuleCertificate().orElse(null);
		return retained != null && verified != null && retained.coefficients().equals(verified.coefficients());
	}

	/**
	 * Keeps fixed actions together, separating each optional recursive phase.
	 *
	 * @param trace the reconstructed symbolic trace, including internal annotations
	 * @param original the input program used to number original clauses
	 * @return immutable action blocks, or null if there is no nonempty initial
	 * fixed segment or extraction is interrupted
	 * @throws IllegalArgumentException if a trace clause is absent from the input
	 */
	private static List<List<WitnessAction>> blocks(List<Part> trace, Lp original) {
		List<List<WitnessAction>> blocks = new ArrayList<>();
		List<WitnessAction> fixed = new ArrayList<>();
		for (Part part : trace) {
			if (Thread.currentThread().isInterrupted()) return null;
			if (!(part.step() instanceof LpDerivationStep.Clause clause)) continue;
			WitnessAction action = new WitnessAction(OriginalLpRules.numberOf(original, clause.rule()), "1");
			if (part.repeated()) {
				if (blocks.isEmpty() && fixed.isEmpty()) return null;
				flushFixed(blocks, fixed);
				blocks.add(List.of(action));
			} else fixed.add(action);
		}
		flushFixed(blocks, fixed);
		return blocks.isEmpty() ? null : List.copyOf(blocks);
	}

	/**
	 * Appends a nonempty fixed segment as an immutable block and clears its buffer.
	 * An empty segment contributes no block.
	 *
	 * @param blocks the mutable list of completed action blocks
	 * @param fixed the mutable buffer of consecutive fixed actions
	 */
	private static void flushFixed(List<List<WitnessAction>> blocks, List<WitnessAction> fixed) {
		if (!fixed.isEmpty()) blocks.add(List.copyOf(fixed));
		fixed.clear();
	}

	/**
	 * Enumerates at most 4096 bounded first passes. Every recursive phase uses
	 * at most 64 steps; full replay retains fact scopes and the entire goal list.
	 * Enumeration is iterative and interruptible, including zero repetitions.
	 *
	 * @param trace the reconstructed symbolic trace to instantiate
	 * @param query the starting query for concrete leftmost replay
	 * @return true if a complete first pass replays within the bounds; false if
	 * no checked combination succeeds or the search is interrupted
	 */
	private static boolean firstPass(List<Part> trace, Function query) {
		int repeated = (int) trace.stream().filter(Part::repeated).count();
		int[] counts = new int[repeated];
		for (int attempt = 0; attempt < 4096; attempt++) {
			if (Thread.currentThread().isInterrupted()) return false;
			List<LpDerivationStep> steps = instantiatePass(trace, counts);
			if (steps != null && LpWitnessSupport.replaySteps(steps, query)) return true;
			if (!nextCounts(counts)) return false;
		}
		return false;
	}

	/**
	 * Expands one proposed pass, retaining every internal scope annotation.
	 * Fixed events occur once; repeated events use their corresponding count.
	 *
	 * @param trace the reconstructed symbolic trace
	 * @param counts one repetition count between 0 and 64 per repeated event,
	 * in trace order
	 * @return the concrete steps, or null if the pass exceeds 4096 clause actions
	 * or 12288 total events including annotations
	 */
	private static List<LpDerivationStep> instantiatePass(List<Part> trace, int[] counts) {
		List<LpDerivationStep> steps = new ArrayList<>();
		int cursor = 0;
		int actions = 0;
		for (Part part : trace) {
			int count = part.repeated() ? counts[cursor++] : 1;
			if (part.step() instanceof LpDerivationStep.Clause) actions += count;
			if (actions > 4096 || steps.size() + count > 12288) return null;
			for (int i = 0; i < count; i++) steps.add(part.step());
		}
		return steps;
	}

	/**
	 * Advances bounded repetition counts with the last phase varying fastest.
	 * Overflow resets trailing counts to zero. An empty vector has no successor.
	 *
	 * @param counts the mutable vector of counts, each between 0 and 64
	 * @return true if the next combination was produced; false if all combinations
	 * have been exhausted, leaving the vector filled with zeros
	 */
	private static boolean nextCounts(int[] counts) {
		int position = counts.length - 1;
		while (position >= 0 && counts[position] == 64) counts[position--] = 0;
		if (position < 0) return false;
		counts[position]++;
		return true;
	}
}
