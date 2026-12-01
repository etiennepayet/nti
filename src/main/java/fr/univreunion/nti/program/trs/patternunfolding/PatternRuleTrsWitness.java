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

package fr.univreunion.nti.program.trs.patternunfolding;

import java.util.ArrayList;
import java.util.List;
import java.util.Optional;

import fr.univreunion.nti.program.pattern.UnaryLinearCertificate;
import fr.univreunion.nti.program.pattern.SpecialRuleCoefficients;
import fr.univreunion.nti.program.pattern.SpecialRuleCertificate;
import fr.univreunion.nti.program.pattern.RefactoredPatternRule;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.patternunfolding.PatternRuleTrsProvenance.Phase;
import fr.univreunion.nti.program.trs.patternunfolding.PatternRuleTrsProvenance.Kind;
import fr.univreunion.nti.program.trs.patternunfolding.patternproducer.CorrectPatternRuleTrsProducer;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.OriginalTrsRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Exports a restricted unary pattern proof using symbolic original-rule replay.
 * Each Proposition 9, single or double context-shift phase is reconstructed
 * from fresh original rules and matched as a context-power identity, valid for
 * every parameter and residual substitution. Composition and reindexing preserve that identity. The
 * special-rule criterion then supplies infinite chaining with n becoming n+k.
 * For refactored proofs, both transformed sides must first be symbolically
 * equal to the original sides, with the same residual variables. The criterion
 * and retained coefficients are rechecked on those transformed sides; original
 * sides still drive provenance replay and the ground starting term.
 * Direct unary linear-system proofs instead retain and recheck a natural
 * affine continuation n becoming a*n+b. Refactored linear proofs are excluded.
 * Two-parameter patterns can be restricted to their common-index diagonal,
 * analyzed afresh and checked by the same unary criteria and symbolic replay.
 * This establishes a certified subfamily without assuming that the original
 * multivariate proof retained an exportable certificate.
 *
 * <p>Blocks have singleton actions at {@code any}, allowing the nested
 * positions of a pumping phase. A pass repeats each original or closing step
 * once and each pumping step multiplier*n+offset (or a fixed number) times. For special
 * rules, starting at max(1, alpha) makes the first remaining block positive in every pass,
 * including when alpha is zero. Direct affine proofs start at one, except
 * for the constant-zero continuation: its fixed point zero is used and
 * zero-count pumping blocks are omitted. No finite sampling is used as an induction
 * argument.</p>
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public final class PatternRuleTrsWitness {
	/** Prevents instantiation. */
	private PatternRuleTrsWitness() {}

	/**
	 * Checks a unary pattern or a certified common-index diagonal and exports its
	 * symbolic derivation phases. Diagonal restriction preserves residual identities.
	 * Work is bounded to 4096 phases/nodes, depth 64 for terms, history depth
	 * 128, and starting parameter 64. Missing original identities are errors;
	 * unsupported proofs, failed checks, limits and interruption return empty.
	 *
	 * @param pattern the winning pattern rule
	 * @param original the original input TRS
	 * @return a justified JSON witness, or empty
	 * @throws IllegalArgumentException if a provenance rule is absent from the input
	 */
	public static Optional<DerivationWitness> extract(PatternRuleTrs pattern, Trs original) {
		if (pattern.getRight() == null || pattern.getLeft().getArity() > 2 ||
				pattern.getRight().getArity() > 2)
			return Optional.empty();
		try {
			if (pattern.getNonTerminationCertificate().orElse(null) instanceof
					SpecialRuleCertificate(var coefficients, var refactoring)) {
				startingIndex(pattern.getAlpha(), coefficients);
				checkRefactoringBounds(refactoring);
			}
			PatternWitnessTerms.checkPattern(pattern.getLeft());
			PatternWitnessTerms.checkPattern(pattern.getRight());
			PatternWitnessTerms.check(pattern.getNonTerminatingTerm());
			PatternRuleTrs copy = pattern.deepCopy();
			if (copy.getLeft().getArity() == 2 || copy.getRight().getArity() == 2)
				copy = diagonal(copy);
			if (copy == null || copy.getNonTerminationCertificate().isEmpty()) return Optional.empty();
			int startIndex = checkedStartingIndex(copy);
			List<Phase> phases = copy.getProvenance().phases()
					.orElseThrow(PatternWitnessTerms.Unavailable::new);
			List<List<WitnessAction>> blocks = checkPhases(copy, original, phases, startIndex == 0);
			Term zero = new Function(FunctionSymbol.intern("0", 0), List.of());
			Optional<PatternRuleTrsReplay> first = PatternRuleTrsReplay.at(copy, original, startIndex, zero);
			return first.map(replay -> new DerivationWitness(DerivationWitness.Strategy.REWRITING,
					replay.source().toString(), List.of(), blocks, "root"));
		} catch (PatternWitnessTerms.Unavailable | ArithmeticException unavailable) {
			return Optional.empty();
		}
	}

	/**
	 * Selects the common-parameter diagonal of a private pattern copy and
	 * independently analyzes it. No multivariate certificate is assumed:
	 * export still requires a fresh unary certificate and symbolic provenance replay.
	 * Both sides retain the same residual-variable identities.
	 *
	 * @param pattern the private bounded pattern copy
	 * @return the analyzed diagonal rule, or null if a simple side cannot be built
	 * @throws PatternWitnessTerms.Unavailable if normalization exceeds the bounds
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static PatternRuleTrs diagonal(PatternRuleTrs pattern) {
		SimplePatternTerm left = diagonalSide(pattern.getLeft());
		SimplePatternTerm right = diagonalSide(pattern.getRight());
		return left == null || right == null ? null : PatternRuleTrs.tryBuild(
				left, right, pattern.getIteration(), pattern.getProvenance());
	}

	/**
	 * Replaces every context power's parameter vector by the sum of its coefficients.
	 * This represents precisely those instances assigning one common value to all
	 * parameters; the base term and residual variables keep their identities.
	 *
	 * @param side the bounded private pattern side
	 * @return its unary diagonal representation, or null if the factory rejects it
	 * @throws PatternWitnessTerms.Unavailable if normalization exceeds the bounds
	 * @throws ArithmeticException if exponent arithmetic overflows
	 */
	private static SimplePatternTerm diagonalSide(SimplePatternTerm side) {
		Substitution substitution = new Substitution();
		for (var entry : side.getPatternSubstitution().getHatFunctionSubstitution())
			substitution.add(entry.getKey(), PatternWitnessTerms.reindex(entry.getValue(), false, 0));
		SimplePatternSubstitution simple = SimplePatternSubstitution.tryBuildTakingOwnership(substitution);
		return simple == null ? null : SimplePatternTerm.tryBuild(side.getBaseTerm(), simple);
	}

	/**
	 * Rechecks the retained continuation and chooses an invariant parameter range.
	 * A natural affine map preserves positive parameters unless both coefficients
	 * are zero; in that case zero itself is a fixed point.
	 *
	 * @param pattern the copied pattern and its candidate certificate
	 * @return the initial parameter for the verified continuation
	 * @throws PatternWitnessTerms.Unavailable if validation fails
	 */
	private static int checkedStartingIndex(PatternRuleTrs pattern) {
		return switch (pattern.getNonTerminationCertificate().orElseThrow()) {
			case SpecialRuleCertificate special ->
					startingIndex(checkSpecialRule(pattern).getAlpha(), special.coefficients());
			case UnaryLinearCertificate linear -> {
				if (!linear.validates(pattern.getLeft(), pattern.getRight()))
					throw new PatternWitnessTerms.Unavailable();
				yield linear.multiplier() == 0 && linear.offset() == 0 ? 0 : 1;
			}
		};
	}

	/**
	 * Checks retained refactored terms before copying them or analyzing them.
	 *
	 * @param refactoring the optional transformed sides
	 * @throws PatternWitnessTerms.Unavailable if their arity or size is unsupported
	 */
	private static void checkRefactoringBounds(RefactoredPatternRule refactoring) {
		if (refactoring == null) return;
		if (refactoring.left().getArity() > 2 || refactoring.right().getArity() > 2)
			throw new PatternWitnessTerms.Unavailable();
		PatternWitnessTerms.checkPattern(refactoring.left());
		PatternWitnessTerms.checkPattern(refactoring.right());
	}

	/**
	 * Validates equivalence of the optional refactoring and rechecks the special
	 * criterion directly, including equality with the retained coefficients.
	 *
	 * @param pattern the fresh original pattern with its copied analysis
	 * @return the directly special rule used to justify infinite chaining
	 * @throws PatternWitnessTerms.Unavailable if the candidate certificate fails
	 */
	private static PatternRuleTrs checkSpecialRule(PatternRuleTrs pattern) {
		SpecialRuleCertificate certificate = pattern.getSpecialRuleCertificate().orElseThrow();
		SimplePatternTerm left = pattern.getLeft();
		SimplePatternTerm right = pattern.getRight();
		RefactoredPatternRule refactoring = certificate.refactoring();
		if (refactoring != null) {
			checkEquivalent(left, refactoring.left());
			checkEquivalent(right, refactoring.right());
			left = refactoring.left();
			right = refactoring.right();
		}
		PatternRuleTrs checked = PatternRuleTrs.tryBuild(left, right, pattern.getIteration());
		SpecialRuleCoefficients coefficients = checked.getDirectSpecialRuleCoefficients()
				.orElseThrow(PatternWitnessTerms.Unavailable::new);
		if (!coefficients.equals(certificate.coefficients())) throw new PatternWitnessTerms.Unavailable();
		return checked;
	}

	/**
	 * Checks a context-power identity for every parameter and residual
	 * substitution. Variable identity is required; independent variant checks
	 * would lose sharing between the left and right sides.
	 *
	 * @param original the original pattern side
	 * @param refactored the corresponding transformed side
	 * @throws PatternWitnessTerms.Unavailable if symbolic equality cannot be proved
	 */
	private static void checkEquivalent(SimplePatternTerm original, SimplePatternTerm refactored) {
		Term before = PatternWitnessTerms.reindex(original.getUpsilon(), false, 0);
		Term after = PatternWitnessTerms.reindex(refactored.getUpsilon(), false, 0);
		if (!before.deepEquals(after)) throw new PatternWitnessTerms.Unavailable();
	}

	/**
	 * Checks the variable-growth inequality using wide arithmetic and selects
	 * a positive parameter at or above the threshold.
	 *
	 * @param alpha the retained threshold
	 * @param c the rechecked special-rule coefficients
	 * @return the bounded positive initial parameter
	 * @throws PatternWitnessTerms.Unavailable if growth or bounds fail
	 */
	private static int startingIndex(int alpha, SpecialRuleCoefficients c) {
		if (alpha < 0 || c.k() < 0) throw new PatternWitnessTerms.Unavailable();
		long start = Math.max(1, alpha);
		if (c.leftA() >= 0) {
			long deficit = (long) c.leftA() * c.k() - ((long) c.rightD() - c.leftD());
			long slope = (long) c.rightA() - c.leftA();
			if (slope < 0 || slope == 0 && deficit > 0) throw new PatternWitnessTerms.Unavailable();
			if (slope > 0 && deficit > 0) start = Math.max(start, (deficit + slope - 1) / slope);
		}
		if (start > 64) throw new PatternWitnessTerms.Unavailable();
		return (int) start;
	}

	/**
	 * Replays every phase on symbolic terms and checks the complete right side.
	 *
	 * @param pattern the fresh checked pattern
	 * @param original the original input TRS
	 * @param phases the proposed flattened history
	 * @param zeroParameter whether the parameter stays at zero
	 * @return the nonempty list of witness blocks
	 * @throws PatternWitnessTerms.Unavailable if a symbolic check fails
	 */
	private static List<List<WitnessAction>> checkPhases(PatternRuleTrs pattern,
			Trs original, List<Phase> phases, boolean zeroParameter) {
		Term current = PatternWitnessTerms.reindex(pattern.getLeft().getUpsilon(), false, 0);
		List<List<WitnessAction>> blocks = new ArrayList<>();
		for (Phase phase : phases) {
			appendBlocks(phase, original, blocks, zeroParameter);
			if (phase.kind() == Kind.ORIGINAL) {
				RuleTrs fresh = phase.rules().getFirst().deepCopy();
				current = PatternWitnessTerms.rewrite(current, fresh.getLeft(), fresh.getRight(), phase.position());
			} else current = replayMacro(current, phase);
		}
		Term target = PatternWitnessTerms.reindex(pattern.getRight().getUpsilon(), false, 0);
		if (blocks.isEmpty() || !current.deepEquals(target)) throw new PatternWitnessTerms.Unavailable();
		return List.copyOf(blocks);
	}

	/**
	 * Checks all rule identities and appends their blocks in execution order.
	 * All but the final action are repeated at the phase parameter; reductions
	 * with a fixed zero count are omitted, including both reductions of a double shift.
	 *
	 * @param phase the proposed original step or macro
	 * @param original the original input TRS
	 * @param blocks the accumulated singleton action blocks
	 * @param zeroParameter whether the parameter stays at zero
	 * @throws PatternWitnessTerms.Unavailable if a rule is unsupported
	 * @throws IllegalArgumentException if a rule is absent from the input
	 */
	private static void appendBlocks(Phase phase, Trs original, List<List<WitnessAction>> blocks,
			boolean zeroParameter) {
		for (int i = 0; i < phase.rules().size(); i++) {
			RuleTrs rule = phase.rules().get(i);
			checkRule(rule);
			int number = OriginalTrsRules.numberOf(original, rule);
			if (i == phase.rules().size() - 1 || phase.offset() > 0 || !phase.fixed() && !zeroParameter)
				blocks.add(block(number));
		}
	}

	/**
	 * Independently reconstructs and applies a Proposition 9 or context-shift
	 * symbolic macro. A context shift repeats at a fixed occurrence and closes
	 * at the macro root; the reconstructed terms include that enclosing context.
	 * A double shift reduces each argument in turn at the macro root and then
	 * closes there, with the same parameter for both reductions.
	 *
	 * @param current the current symbolic term
	 * @param phase the proposed macro and parameter transformation
	 * @return the checked symbolic successor
	 * @throws PatternWitnessTerms.Unavailable if reconstruction or matching fails
	 */
	private static Term replayMacro(Term current, Phase phase) {
		List<RuleTrs> rules = phase.rules();
		PatternRuleTrs macro = switch (phase.kind()) {
			case PROPOSITION_9 -> CorrectPatternRuleTrsProducer.checkProp9At(
					rules.getFirst(), rules.getLast(), phase.occurrence());
			case CONTEXT_SHIFT -> CorrectPatternRuleTrsProducer.checkContextShiftAt(
					rules.getFirst(), rules.getLast(), phase.occurrence());
			case TWO_CONTEXT_SHIFTS -> CorrectPatternRuleTrsProducer.checkTwoContextShifts(
					rules.getFirst(), rules.get(1), rules.getLast());
			default -> throw new PatternWitnessTerms.Unavailable();
		};
		if (macro == null) throw new PatternWitnessTerms.Unavailable();
		Term left = PatternWitnessTerms.reindex(macro.getLeft().getUpsilon(), phase.multiplier(), phase.offset());
		Term right = PatternWitnessTerms.reindex(macro.getRight().getUpsilon(), phase.multiplier(), phase.offset());
		return PatternWitnessTerms.rewrite(current, left, right, phase.position());
	}

	/**
	 * Rejects generalized or oversized rules before copying or matching them.
	 *
	 * @param rule the original rule
	 * @throws PatternWitnessTerms.Unavailable if the rule is unsupported
	 */
	private static void checkRule(RuleTrs rule) {
		PatternWitnessTerms.check(rule.getLeft());
		PatternWitnessTerms.check(rule.getRight());
		if (rule.isGeneralized() || rule.getLeft().containsHatSubterm() || rule.getRight().containsHatSubterm())
			throw new PatternWitnessTerms.Unavailable();
	}

	/**
	 * Builds a singleton block allowing the proven rewrite occurrence.
	 *
	 * @param number the original-input rule number
	 * @return the singleton action block
	 */
	private static List<WitnessAction> block(int number) {
		return List.of(new WitnessAction(number, "any"));
	}
}
