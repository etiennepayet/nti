/*
 * Copyright 2025 Etienne Payet <etienne.payet at univ-reunion.fr>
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

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import fr.univreunion.nti.program.lp.Mode;
import fr.univreunion.nti.program.lp.Lp;
import fr.univreunion.nti.program.lp.RuleLp;
import fr.univreunion.nti.program.lp.BinaryRuleLp;
import fr.univreunion.nti.program.lp.LpDerivationStep;
import fr.univreunion.nti.program.lp.binaryunfolding.LpWitnessSupport;
import fr.univreunion.nti.program.pattern.SpecialRuleCertificate;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternSubstitution;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;
import fr.univreunion.nti.term.Function;

/**
 * Handles the nontermination-witness behavior of logic programming
 * pattern rules.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */

public final class PatternRuleLpWitness {

	/**
	 * A short String representation of a logic programming
	 * pattern-rule witness.
	 */
	static final String SHORT_DESCRIPTION =
			"(extracted from a LP pattern rule [Payet, ICLP'25])";

	/**
	 * Checks whether the given pattern rule is a nontermination
	 * witness of the given mode.
	 *
	 * @param patternRule a pattern rule used as a nontermination
	 * witness
	 * @param mode a mode whose nontermination is to be proved
	 * @return a nonterminating atomic query corresponding to
	 * <code>mode</code>, or <code>null</code> if
	 * <code>patternRule</code> is not a nontermination witness of
	 * <code>mode</code>
	 */
	static Function provesNonTerminationOf(
			PatternRuleLp patternRule,
			Mode mode) {

		Function nonterminating = patternRule.getNonTerminatingTerm();

		if (nonterminating != null &&
				nonterminating.getRootSymbol() == mode.getPredSymbol())
			return nonterminating;

		return null;
	}

	/**
	 * Exports finite original-clause histories with ordinary pattern sides,
	 * including prefixes resolved by original or finitely derived facts and
	 * optional pending suffixes. Nested fact scopes must close completely before
	 * the next caller goal is selected.
	 * All goals retain their shared substitutions during scoped replay.
	 * Generic SLD reconstruction checks both endpoints under one renaming.
	 * A fresh special-rule analysis justifies infinite continuation; replay of
	 * the starting query is an additional check, never the induction argument.
	 * Symbolic recipes additionally support parameter-dependent facts built by
	 * Proposition 2 or context shifts, reconstructed by ParameterizedLpWitness.
	 * Their continuation can use a direct unary affine certificate or a fresh
	 * unary certificate for the common-index diagonal of a two-parameter rule.
	 * Missing or unsupported provenance remains unavailable.
	 * Refactoring is independently recomputed on the ordinary sides.
	 *
	 * @param pattern the winning pattern proof
	 * @param original the input program
	 * @param mode the claimed mode
	 * @param query the claimed starting query
	 * @return the verified leftmost witness, or empty
	 * @throws IllegalArgumentException if a retained clause is absent from the input
	 */
	public static Optional<DerivationWitness> extract(PatternRuleLp pattern, Lp original,
			Mode mode, Function query) {
		if (pattern.derivation() != null && pattern.derivation().pumping())
			return ParameterizedLpWitness.extract(pattern, original, mode, query);
		if (pattern.history() == null || pattern.getRight() == null ||
				pattern.getLeft().getArity() > 1 || pattern.getRight().getArity() > 1 ||
				!LpWitnessSupport.bounded(query) || LpWitnessSupport.incompatibleMode(original.getMode(), mode, query))
			return Optional.empty();
		Term left = pattern.getLeft().getUpsilon();
		Term right = pattern.getRight().getUpsilon();
		if (!LpWitnessSupport.bounded(left) || !LpWitnessSupport.bounded(right) ||
				!(left instanceof Function head) || !(right instanceof Function body)) return Optional.empty();
		List<LpDerivationStep> steps = pattern.history().steps();
		if (steps == null) return Optional.empty();
		List<RuleLp> clauses = steps.stream().filter(LpDerivationStep.Clause.class::isInstance)
				.map(step -> ((LpDerivationStep.Clause) step).rule()).toList();
		BinaryRuleLp macro = LpWitnessSupport.checkMacro(new BinaryRuleLp(head, body, 0), steps);
		if (macro == null || !checksCertificate(pattern, head, body, query) ||
				!LpWitnessSupport.replaySteps(steps, query)) return Optional.empty();
		List<WitnessAction> actions = LpWitnessSupport.originalActions(clauses, original);
		return actions == null ? Optional.empty() : Optional.of(new DerivationWitness(
				DerivationWitness.Strategy.LEFTMOST, query.toString(), List.of(), List.of(actions), "root"));
	}

	/**
	 * Rechecks the retained representation and independently certifies the
	 * ordinary SLD endpoints. Fact substitutions may move constructor growth
	 * from a pattern substitution into its base term, changing coefficients
	 * without changing the starting query or the continued derivation.
	 *
	 * @param pattern the retained pattern proof and its candidate certificate
	 * @param head the original macro's ordinary head
	 * @param body the original macro's ordinary continued atom
	 * @param query the claimed starting singleton query
	 * @return true if the retained analysis is consistent and a fresh ordinary
	 * special-rule analysis independently certifies the same starting query
	 */
	private static boolean checksCertificate(PatternRuleLp pattern, Function head, Function body, Function query) {
		if (!checksRetainedCertificate(pattern, query)) return false;
		Map<Term, Term> copies = new HashMap<>();
		SimplePatternTerm left = SimplePatternTerm.tryBuild(head.deepCopy(copies), SimplePatternSubstitution.empty());
		SimplePatternTerm right = SimplePatternTerm.tryBuild(body.deepCopy(copies), SimplePatternSubstitution.empty());
		PatternRuleLp fresh = PatternRuleLp.tryBuild(left, right, 0);
		return fresh != null && fresh.getSpecialRuleCertificate().isPresent() &&
				LpWitnessSupport.bounded(fresh.getNonTerminatingTerm()) &&
				fresh.getNonTerminatingTerm().isVariantOf(query);
	}

	/**
	 * Recomputes analysis on the original pattern representation without
	 * trusting cached coefficients, thresholds or refactored terms.
	 *
	 * @param pattern the retained pattern proof
	 * @param query the claimed starting query
	 * @return true if the recomputed coefficients, threshold and query agree
	 */
	private static boolean checksRetainedCertificate(PatternRuleLp pattern, Function query) {
		SpecialRuleCertificate certificate = pattern.getSpecialRuleCertificate().orElse(null);
		if (certificate == null || !LpWitnessSupport.bounded(pattern.getLeft().getBaseTerm()) ||
				!LpWitnessSupport.bounded(pattern.getRight().getBaseTerm())) return false;
		Map<Term, Term> copies = new HashMap<>();
		PatternRuleLp fresh = PatternRuleLp.tryBuild(
				pattern.getLeft().deepCopy(copies), pattern.getRight().deepCopy(copies), 0);
		return fresh != null && fresh.getSpecialRuleCertificate().map(SpecialRuleCertificate::coefficients)
				.filter(certificate.coefficients()::equals).isPresent() &&
				fresh.getAlpha() == pattern.getAlpha() && LpWitnessSupport.bounded(fresh.getNonTerminatingTerm()) &&
				fresh.getNonTerminatingTerm().isVariantOf(query);
	}

	/**
	 * Disables construction.
	 */
	private PatternRuleLpWitness() {
	}
}
