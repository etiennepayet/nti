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

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.program.witness.WitnessJson;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Tests bounded extraction independently of SAT, then checks integration with
 * real automaton proofs. Successful witnesses are replayed for five passes.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class RegularLanguageWitnessExtractorTest {
	/**
	 * Checks an exact cycle, including detection before visited-state pruning.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void exactCycle() throws IOException {
		List<RuleTrs> rules = rules("a -> b", "b -> a");
		DerivationWitness witness = extract("a", rules);
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		assertEquals(List.of(List.of(new WitnessAction(1, "root"), new WitnessAction(2, "root"))), witness.loop());
		replay(witness, rules);
	}

	/**
	 * Checks a two-step stem followed by a context loop at a non-unary position.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void stemAndNestedContext() throws IOException {
		List<RuleTrs> rules = rules("seed -> u", "u -> a", "a -> pair(c,box(a))");
		DerivationWitness witness = extract("seed", rules);
		assertEquals(List.of(new WitnessAction(1, "root"), new WitnessAction(2, "root")), witness.stem());
		assertEquals(List.of(List.of(new WitnessAction(3, "root"))), witness.loop());
		assertEquals("2.1", witness.loopPrefix());
		replay(witness, rules);
	}

	/**
	 * Preserves non-root positions inside the repeating derivation.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void nonRootRewriteInLoop() throws IOException {
		List<RuleTrs> rules = rules("a -> b", "f(b) -> box(f(a))");
		DerivationWitness witness = extract("f(a)", rules);
		assertEquals("1", witness.loopPrefix());
		assertEquals(List.of(List.of(new WitnessAction(1, "1"), new WitnessAction(2, "root"))), witness.loop());
		replay(witness, rules);
	}

	/**
	 * Continues after a dead branch and exports a reachable exact cycle with a stem.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void deadBranchDoesNotHideReachableCycle() throws IOException {
		List<RuleTrs> rules = rules("seed -> dead", "seed -> a", "a -> b", "b -> a");
		DerivationWitness witness = extract("seed", rules);
		assertEquals(List.of(new WitnessAction(2, "root")), witness.stem());
		assertEquals("root", witness.loopPrefix());
		replay(witness, rules);
	}

	/**
	 * Checks each independent bound without depending on timing.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void respectsEverySearchBound() throws IOException {
		List<RuleTrs> cycle = rules("a -> b", "b -> a");
		assertUnavailable("a", cycle, new RegularLanguageWitnessExtractor.Limits(1, 20, 100, 10, 100));
		assertUnavailable("a", cycle, new RegularLanguageWitnessExtractor.Limits(10, 1, 100, 10, 100));
		assertUnavailable("a", cycle, new RegularLanguageWitnessExtractor.Limits(10, 20, 1, 10, 100));
		assertUnavailable("a", rules("a -> box(box(a))"),
				new RegularLanguageWitnessExtractor.Limits(10, 20, 100, 1, 100));
		assertUnavailable("a", rules("a -> pair(a,a)"),
				new RegularLanguageWitnessExtractor.Limits(10, 20, 100, 10, 2));
		assertUnavailable("box(box(a))", cycle, new RegularLanguageWitnessExtractor.Limits(10, 20, 100, 1, 100));
	}

	/**
	 * Rejects terms and rules outside the ground extraction domain and finite paths.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void refusesUnsupportedOrFiniteDerivations() throws IOException {
		assertUnavailable("a", rules("a -> b"), RegularLanguageWitnessExtractor.DEFAULT_LIMITS);
		assertUnavailable("X", rules("a -> a"), RegularLanguageWitnessExtractor.DEFAULT_LIMITS);
		assertUnavailable("f(a)", rules("f(X) -> Y"), RegularLanguageWitnessExtractor.DEFAULT_LIMITS);
		assertThrows(IllegalArgumentException.class,
				() -> new RegularLanguageWitnessExtractor.Limits(0, 1, 1, 1, 1));
	}

	/**
	 * Stops without clearing interruption or changing the caller's rule objects.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void respectsInterruption() throws IOException {
		List<RuleTrs> rules = rules("a -> a");
		Term start = parse("a");
		Thread.currentThread().interrupt();
		try {
			assertTrue(RegularLanguageWitnessExtractor.extract(trs(rules), rules, start,
					RegularLanguageWitnessExtractor.DEFAULT_LIMITS).isEmpty());
			assertTrue(Thread.currentThread().isInterrupted());
		} finally {
			Thread.interrupted();
		}
	}

	/**
	 * Checks identity-based numbering and rejects copied or incomplete inputs.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void originalRuleIdentitySurvivesReordering() throws IOException {
		List<RuleTrs> rules = rules("unused -> other", "seed -> a", "a -> box(a)");
		List<RuleTrs> reversed = new ArrayList<>(rules);
		Collections.reverse(reversed);
		Term start = parse("seed");
		String before = rules.toString();
		DerivationWitness witness = RegularLanguageWitnessExtractor.extract(trs(reversed), rules, start,
				RegularLanguageWitnessExtractor.DEFAULT_LIMITS).orElseThrow();
		assertEquals(List.of(new WitnessAction(2, "root")), witness.stem());
		assertEquals(List.of(List.of(new WitnessAction(1, "root"))), witness.loop());
		replay(witness, reversed);
		assertEquals(before, rules.toString());
		Trs foreign = trs(rules("unused -> other", "seed -> a", "a -> box(a)"));
		assertThrows(IllegalArgumentException.class, () -> RegularLanguageWitnessExtractor.extract(
				foreign, rules, start, RegularLanguageWitnessExtractor.DEFAULT_LIMITS));
		Trs incomplete = trs(rules.subList(1, rules.size()));
		assertThrows(IllegalArgumentException.class, () -> RegularLanguageWitnessExtractor.extract(
				incomplete, rules, start, RegularLanguageWitnessExtractor.DEFAULT_LIMITS));
	}

	/**
	 * Checks on-demand integration with real automaton proofs at all verbosity levels.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void automatonArgumentExportsWithoutChangingProof() throws IOException {
		String expected = null;
		for (Verbosity verbosity : Verbosity.values()) {
			List<RuleTrs> rules = rules("f(X) -> pair(f(X),pair(X,c))");
			Trs trs = trs(rules);
			Proof proof = new TechRegularLanguageNonTermination().run(trs, new AnalysisContext(verbosity, null, true));
			assertEquals(Proof.ProofResult.NO, proof.getResult());
			Argument argument = proof.getArgument();
			assertEquals("regular tree language", argument.getWitnessKind());
			String before = proof.toString();
			assertTrue(argument.getWitness(null).isEmpty());
			DerivationWitness witness = argument.getWitness(trs).orElseThrow();
			assertEquals(witness, argument.getWitness(trs).orElseThrow());
			replay(witness, rules);
			assertEquals(before, proof.toString());
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected != null) assertEquals(expected, json);
			expected = json;
		}
	}

	/**
	 * Obtains a witness under the production limits.
	 *
	 * @param start the start term text
	 * @param rules the original rules
	 * @return the extracted witness
	 * @throws IOException if parsing fails
	 */
	private static DerivationWitness extract(String start, List<RuleTrs> rules) throws IOException {
		return RegularLanguageWitnessExtractor.extract(trs(rules), rules, parse(start),
				RegularLanguageWitnessExtractor.DEFAULT_LIMITS).orElseThrow();
	}

	/**
	 * Checks that a bounded unsuccessful extraction returns no witness.
	 *
	 * @param start the start term text
	 * @param rules the original rules
	 * @param limits the extraction bounds
	 * @throws IOException if parsing fails
	 */
	private static void assertUnavailable(String start, List<RuleTrs> rules,
			RegularLanguageWitnessExtractor.Limits limits) throws IOException {
		assertTrue(RegularLanguageWitnessExtractor.extract(trs(rules), rules, parse(start), limits).isEmpty());
	}

	/**
	 * Independently applies the stem and five passes at successively prefixed positions.
	 * Also checks that each result contains the same loop source at the next focus.
	 *
	 * @param witness the exported witness
	 * @param rules the input rules in export order
	 * @throws IOException if parsing fails
	 */
	private static void replay(DerivationWitness witness, List<RuleTrs> rules) throws IOException {
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertEquals(1, witness.loop().size());
		assertFalse(witness.loop().getFirst().isEmpty());
		Term current = parse(witness.start());
		for (WitnessAction action : witness.stem()) current = apply(current, rules, action, new Position());
		Term source = current.deepCopy();
		Position prefix = new Position();
		for (int pass = 0; pass < 5; pass++) {
			for (WitnessAction action : witness.loop().getFirst()) current = apply(current, rules, action, prefix);
			prefix = append(prefix, witness.loopPrefix());
			assertTrue(source.deepEquals(current.get(prefix)));
		}
	}

	/**
	 * Matches an original rule independently at a precise exported position.
	 *
	 * @param source the source term
	 * @param rules the original rules
	 * @param action the exported action
	 * @param prefix the current loop prefix
	 * @return the rewritten term
	 */
	private static Term apply(Term source, List<RuleTrs> rules, WitnessAction action, Position prefix) {
		assertNotEquals("any", action.position());
		Position position = append(prefix, action.position());
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(source.get(position), substitution));
		return source.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Appends a one-based witness position to an internal prefix.
	 *
	 * @param prefix the internal prefix
	 * @param suffix the witness position
	 * @return the concatenated position
	 */
	private static Position append(Position prefix, String suffix) {
		if (!suffix.equals("root"))
			for (String index : suffix.split("[.]")) prefix = prefix.addLast(Integer.parseInt(index) - 1);
		return prefix;
	}

	/**
	 * Parses a term with its own variable scope.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if parsing fails
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Parses rules with independent variable scopes.
	 *
	 * @param texts the rule texts
	 * @return the parsed rules
	 * @throws IOException if parsing fails
	 */
	private static List<RuleTrs> rules(String... texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}

	/**
	 * Wraps original rule objects in a full-rewriting input.
	 *
	 * @param rules the original rule objects
	 * @return the input TRS
	 */
	private static Trs trs(List<RuleTrs> rules) {
		return new Trs("automaton-witness", rules, "FULL");
	}
}
