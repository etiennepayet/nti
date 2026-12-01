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

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.List;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.*;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.Variable;

/**
 * Replays exported actions on original rules, independently of proof traces.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class DirectWitnessTest {
	/**
	 * Checks input-rule numbering and repeated variables in a root cycle.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void rootCyclesKeepInputNumbersAndVariableSharing() throws IOException {
		DerivationWitness witness = check(new TechRootVariantCycle(),
				"unused(a) -> a", "f(X,X) -> g(X,X)", "g(Y,Y) -> f(Y,Y)");
		assertEquals(List.of(new WitnessAction(2, "root"), new WitnessAction(3, "root")),
				witness.loop().getFirst());
		assertEquals("f(_0,_0)", witness.start());
	}

	/**
	 * Checks that a one-rule variant cycle exports a single action.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void oneRuleVariantCycleUsesOneAction() throws IOException {
		assertEquals(1, check(new TechRootVariantCycle(),
				"f(X,Y) -> f(Y,X)").loop().getFirst().size());
	}

	/**
	 * Replays generalized rules with root and nested extra-variable occurrences.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void generalizedRulesCanRestartAtRootOrBelowAContext() throws IOException {
		for (String rule : List.of("f(X) -> Y", "f(X) -> g(X,Y)")) {
			DerivationWitness witness = check(new TechGeneralizedRule(),
					"unused(a) -> a", rule);
			assertEquals(List.of(new WitnessAction(2, "any")), witness.loop().getFirst());
		}
	}

	/**
	 * Checks that the context prefix is accumulated once per complete pass.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void groundContextLoopAccumulatesThePrefixOncePerPass() throws IOException {
		DerivationWitness witness = check(new TechGroundContextLoop(),
				"f(a) -> h(a,g(a))", "g(a) -> f(a)");
		assertEquals("2", witness.loopPrefix());
		assertEquals(List.of(new WitnessAction(1, "root"), new WitnessAction(2, "2")),
				witness.loop().getFirst());
	}

	/**
	 * Checks the conversion of word offsets into right-spine positions.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void rightSpineOffsetsBecomeSecondArgumentPositions() throws IOException {
		DerivationWitness witness = check(new TechRightSpineLoop(),
				"f(a,f(a,f(b,f(X,Y)))) -> f(b,f(c,f(b,f(a,f(a,f(a,f(X,Y)))))))",
				"f(a,f(c,f(X,Y))) -> f(b,f(X,Y))");
		assertEquals(12, witness.loop().getFirst().size());
		assertNotEquals("root", witness.loopPrefix());
	}

	/**
	 * Replays the original-rule steps of a forward-closure ground cycle.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void forwardClosureExportsOriginalRuleApplications() throws IOException {
		DerivationWitness witness = check(new TechForwardClosureGroundCycle(),
				"f(f(Y,P),f(Z,f(X,a))) -> f(f(Z,f(Y,a)),f(P,X))");
		assertEquals(17, witness.loop().getFirst().size());
		assertEquals("root", witness.loopPrefix());
	}

	/**
	 * Replays the Owl rule using varying permitted positions.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void owlUsesOneRuleAtChangingPositions() throws IOException {
		DerivationWitness witness = check(new TechOwlRule(),
				"unused(a) -> a", "a(a(d,X),Y) -> a(Y,a(X,Y))");
		assertEquals("a(a(d,d),a(d,d))", witness.start());
		assertEquals(List.of(new WitnessAction(2, "any")), witness.loop().getFirst());
	}

	/**
	 * Checks that the exported loop includes both unfolding directions.
	 *
	 * @throws IOException if test input parsing or file access fails
	 */
	@Test
	void synchronizedLoopIncludesBackwardAndForwardSteps() throws IOException {
		DerivationWitness witness = check(new TechSynchronizedArgumentLoop(),
				"eq(n__zero,n__zero) -> true",
				"eq(n__s(X),n__s(Y)) -> eq(activate(X),activate(Y))",
				"eq(X,Y) -> false",
				"inf(X) -> cons(X,n__inf(n__s(X)))",
				"take(zero,X) -> nil",
				"take(s(X),cons(Y,L)) -> cons(activate(Y),n__take(activate(X),activate(L)))",
				"length(nil) -> zero",
				"length(cons(X,L)) -> s(n__length(activate(L)))",
				"zero -> n__zero", "s(X) -> n__s(X)", "inf(X) -> n__inf(X)",
				"take(X1,X2) -> n__take(X1,X2)", "length(X) -> n__length(X)",
				"activate(n__zero) -> zero", "activate(n__s(X)) -> s(X)",
				"activate(n__inf(X)) -> inf(activate(X))",
				"activate(n__take(X1,X2)) -> take(activate(X1),activate(X2))",
				"activate(n__length(X)) -> length(activate(X))", "activate(X) -> X");
		assertEquals(13, witness.loop().getFirst().size());
	}

	/**
	 * Builds a TRS, exports a direct proof and replays six loop passes.
	 *
	 * @param technique the proof technique to run
	 * @param texts the original rules in input order
	 * @return the exported and replayed witness
	 * @throws IOException if a rule or the starting term cannot be parsed
	 */
	private static DerivationWitness check(ProofTechnique technique, String... texts)
			throws IOException {
		List<RuleTrs> rules = new ArrayList<>();
		ParserString parser = new ParserString();
		for (String text : texts)
			rules.add(parser.parseTrsRule(text, new HashMap<>()));
		Trs trs = new Trs("witness test", rules, "FULL");
		Proof proof = technique.run(trs, new AnalysisContext(false, null));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		DerivationWitness witness = proof.getArgument().getWitness(trs).orElseThrow();
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		Term start = parser.parseTerm(witness.start(), new HashMap<>());
		Term current = start;
		Position prefix = new Position();
		for (int pass = 0; pass < 6; pass++) {
			for (WitnessAction action : witness.loop().getFirst())
				current = apply(current, start, rules, action, prefix);
			prefix = append(prefix, position(witness.loopPrefix()));
		}
		return witness;
	}

	/**
	 * Replays one witness action using a fresh copy of an original rule.
	 *
	 * @param term the current term
	 * @param start the starting term used to instantiate extra RHS variables
	 * @param rules the original rules in input order
	 * @param action the action to replay
	 * @param prefix the position prefix for the current pass
	 * @return the term resulting from the rewrite
	 * @throws AssertionError if no permitted position allows the action
	 */
	private static Term apply(Term term, Term start, List<RuleTrs> rules,
			WitnessAction action, Position prefix) {
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		List<Position> positions = new ArrayList<>();
		if (action.position().equals("any")) {
			for (Position relative : term.get(prefix))
				positions.add(append(prefix, relative));
		} else positions.add(append(prefix, position(action.position())));
		for (Position position : positions) {
			Substitution substitution = new Substitution();
			if (!rule.getLeft().isMoreGeneralThan(term.get(position), substitution)) continue;
			// Generalized rules allow fresh RHS variables to receive the seed.
			for (Variable variable : rule.getRight().getVariables())
				if (!rule.getLeft().contains(variable))
					substitution.add(variable, start);
			return term.replace(position, rule.getRight().apply(substitution));
		}
		throw new AssertionError("Cannot replay " + action + " in " + term);
	}

	/**
	 * Converts a precise witness position to an internal zero-based position.
	 *
	 * @param text the dot-separated position or {@code root}
	 * @return the corresponding internal position
	 */
	private static Position position(String text) {
		Position result = new Position();
		if (!text.equals("root"))
			for (String index : text.split("\\."))
				result = result.addLast(Integer.parseInt(index) - 1);
		return result;
	}

	/**
	 * Concatenates two positions without modifying either input.
	 *
	 * @param first the prefix position
	 * @param second the suffix position
	 * @return the concatenated position
	 */
	private static Position append(Position first, Position second) {
		Position result = first;
		for (int index : second) result = result.addLast(index);
		return result;
	}
}
