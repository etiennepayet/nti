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
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.recurrentpair.RecurrentPair;
import fr.univreunion.nti.program.trs.Parameters;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.argument.ArgumentRecurrentPairTrs;
import fr.univreunion.nti.program.trs.prooftech.dependencypair.DependencyPairProblem;
import fr.univreunion.nti.program.trs.prooftech.dependencypair.processor.PayetRuleUnfoldingDependencyPairProcessor;
import fr.univreunion.nti.program.trs.ruleunfolding.comp.UnfoldedRuleTrsComp;
import fr.univreunion.nti.program.trs.ruleunfolding.unit.UnfoldedRuleTrsUnit;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Checks recurrent-pair export and independently replays parameterized passes.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class RecurrentPairWitnessTest {
	private static final String FIRST = "f(X,s(s(s(Y)))) -> f(s(s(X)),s(Y))";
	private static final String SECOND = "f(X,s(s(s(z)))) -> f(z,s(s(s(s(s(s(s(X))))))))";

	/**
	 * Checks both chain orientations, original numbering, copies and a delta
	 * greater than one. The block counts are 1,2 then 1,4 then 1,6, etc.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void exportsBothOrientationsWithPrecisePositions() throws IOException {
		List<RuleTrs> rules = rules("unused(c) -> c", FIRST, SECOND);
		Trs trs = new Trs("orientations", rules, "FULL");
		String before = rules.toString();
		String expected = null;
		for (boolean swapped : List.of(false, true)) {
			RuleTrs first = rules.get(swapped ? 2 : 1);
			RuleTrs second = rules.get(swapped ? 1 : 2);
			UnfoldedRuleTrsComp unfolded = composed(first, second).deepCopy();
			Argument argument = unfolded.nonTerminationTest();
			assertInstanceOf(ArgumentRecurrentPairTrs.class, argument);
			DerivationWitness witness = argument.getWitness(trs).orElseThrow();
			assertEquals("f(z,s(s(s(z))))", witness.start());
			assertEquals(List.of(List.of(new WitnessAction(3, "root")),
					List.of(new WitnessAction(2, "root"))), witness.loop());
			replay(witness, rules, pair(first, second), List.of("root", "root"),
					List.of(List.of("root"), List.of("root")));
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
		assertEquals(before, rules.toString());
	}

	/**
	 * Covers t = x, n1 = 0 and skipping chain 1 on the first pass.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void exportsVariableTWithAnInitiallyEmptySecondBlock() throws IOException {
		List<RuleTrs> rules = rules("f(X,s(s(Y))) -> f(X,s(Y))",
				"f(X,s(z)) -> f(s(X),s(X))");
		RecurrentPair pair = pair(rules.get(0), rules.get(1));
		assertTrue(pair.getT().isVariable());
		assertEquals(0, pair.getN1());
		assertEquals(pair.getM2(), pair.getN4());
		DerivationWitness witness = composed(rules.get(0), rules.get(1)).nonTerminationTest()
				.getWitness(new Trs("variable t", rules, "FULL")).orElseThrow();
		replay(witness, rules, pair, List.of("root", "root"),
				List.of(List.of("root"), List.of("root")));
	}

	/**
	 * Covers ground t with a positive n3 after the builder adjusts the base s.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void exportsGroundTWithAnAdjustedBase() throws IOException {
		List<RuleTrs> rules = rules("f(X,s(s(Y))) -> f(s(X),s(Y))",
				"f(X,s(z)) -> f(s(s(z)),s(X))");
		RecurrentPair pair = pair(rules.get(0), rules.get(1));
		assertTrue(pair.getT().isGround());
		assertEquals(2, pair.getN3());
		assertEquals(1, pair.getM2());
		DerivationWitness witness = new ArgumentRecurrentPairTrs(pair,
				composed(rules.get(0), rules.get(1)))
				.getWitness(new Trs("ground t", rules, "FULL")).orElseThrow();
		replay(witness, rules, pair, List.of("root", "root"),
				List.of(List.of("root"), List.of("root")));
	}

	/**
	 * Checks that a context on just one chain widens positions in both blocks,
	 * including the block whose own result stays at its local root.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void oneContextualChainRequiresAnyInBothBlocks() throws IOException {
		for (int contextual = 0; contextual < 2; contextual++) {
			List<RuleTrs> chains = rules(FIRST, SECOND);
			List<RuleTrs> rules = rules(FIRST, SECOND);
			RuleTrs wrapped = new RuleTrs(rules.get(contextual).getLeft(),
					new Function(
							FunctionSymbol.intern("box", 1),
							List.of(rules.get(contextual).getRight())));
			rules.set(contextual, wrapped);
			for (int i = 0; i < 2; i++)
				chains.get(i).setDerivation(UnfoldingDerivation.input(
						rules.get(i), i == contextual ? new Position(0) : new Position()));
			DerivationWitness witness = composed(chains.get(0), chains.get(1)).nonTerminationTest()
					.getWitness(new Trs("one context", rules, "FULL")).orElseThrow();
			assertTrue(witness.loop().stream().flatMap(List::stream)
					.allMatch(action -> action.position().equals("any")));
			replay(witness, rules, pair(chains.get(0), chains.get(1)),
					contextual == 0 ? List.of("root", "1") : List.of("1", "root"),
					List.of(List.of("root"), List.of("root")));
		}
	}

	/**
	 * Checks that replay uses the specialized endpoints accepted by the builder,
	 * without modifying the original rules or certificate on repeated export.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void exportsSpecializedSideArguments() throws IOException {
		List<RuleTrs> rules = rules("f(X,s(s(Y)),Z) -> f(X,s(Y),a)",
				"f(X,s(z),a) -> f(s(X),s(X),a)");
		Trs trs = new Trs("specialization", rules, "FULL");
		UnfoldedRuleTrsComp unfolded = composed(rules.get(0), rules.get(1));
		Argument argument = unfolded.nonTerminationTest();
		assertInstanceOf(ArgumentRecurrentPairTrs.class, argument);
		String before = rules.toString();
		String certificate = argument.toString();
		DerivationWitness witness = argument.getWitness(trs).orElseThrow();
		assertEquals("f(z,s(z),a)", witness.start());
		assertEquals(witness, argument.getWitness(trs).orElseThrow());
		assertEquals(before, rules.toString());
		assertEquals(certificate, argument.toString());
	}

	/**
	 * Checks two multi-step chains with non-root rewrites but no discarded
	 * context, so their precise positions remain valid in every repetition.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void exportsMultistepChainsWithPreciseInternalPositions() throws IOException {
		List<RuleTrs> rules = rules("unused(c) -> c",
				"f(X,s(s(s(Y)))) -> f(h(X),s(Y))", "h(X) -> s(s(X))",
				"f(X,s(s(s(z)))) -> f(z,k(X))", "k(X) -> s(s(s(s(s(s(s(X)))))))");
		List<RuleTrs> chains = rules(FIRST, SECOND);
		chains.get(0).setDerivation(UnfoldingDerivation.forward(
				UnfoldingDerivation.of(rules.get(1)), rules.get(2), new Position(0)));
		chains.get(1).setDerivation(UnfoldingDerivation.forward(
				UnfoldingDerivation.of(rules.get(3)), rules.get(4), new Position(1)));
		DerivationWitness witness = composed(chains.get(0), chains.get(1)).nonTerminationTest()
				.getWitness(new Trs("multi-step", rules, "FULL")).orElseThrow();
		assertEquals(List.of(List.of(new WitnessAction(4, "root"), new WitnessAction(5, "2")),
				List.of(new WitnessAction(2, "root"), new WitnessAction(3, "1"))), witness.loop());
		replay(witness, rules, pair(chains.get(0), chains.get(1)), List.of("root", "root"),
				List.of(List.of("root", "2"), List.of("root", "1")));
	}

	/**
	 * Checks accumulation of distinct contexts inside and between passes.
	 * Chain 1 has two steps and focus 1.1; chain 2 has focus 2.
	 *
	 * @throws IOException if a test rule or term cannot be parsed
	 */
	@Test
	void exportsContextualChainsWithVerifiedAnyPositions() throws IOException {
		List<RuleTrs> rules = rules("f(X,s(s(s(Y)))) -> box(g(X,Y))",
				"g(X,Y) -> wrap(f(s(s(X)),s(Y)))",
				"f(X,s(s(s(z)))) -> wrap(c,f(z,s(s(s(s(s(s(s(X)))))))))");
		List<RuleTrs> chains = rules(FIRST, SECOND);
		chains.get(0).setDerivation(UnfoldingDerivation.compose(
				UnfoldingDerivation.input(rules.get(0), new Position(0)),
				UnfoldingDerivation.input(rules.get(1), new Position(0))));
		chains.get(1).setDerivation(UnfoldingDerivation.input(rules.get(2), new Position(1)));
		DerivationWitness witness = composed(chains.get(0), chains.get(1)).deepCopy().nonTerminationTest()
				.getWitness(new Trs("contexts", rules, "FULL")).orElseThrow();
		assertEquals(List.of(List.of(new WitnessAction(3, "any")),
				List.of(new WitnessAction(1, "any"), new WitnessAction(2, "any"))), witness.loop());
		replay(witness, rules, pair(chains.get(0), chains.get(1)), List.of("2", "1.1"),
				List.of(List.of("root"), List.of("root", "1")));
	}

	/**
	 * Refuses absent, foreign, malformed and generalized provenance, even if
	 * the associated endpoints themselves form a valid recurrent pair.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void refusesMissingOrInvalidProvenance() throws IOException {
		List<RuleTrs> rules = rules(FIRST, SECOND);
		Trs trs = new Trs("invalid", rules, "FULL");
		RecurrentPair pair = pair(rules.get(0), rules.get(1));
		UnfoldedRuleTrsComp unfolded = composed(rules.get(0), rules.get(1));
		Argument argument = new ArgumentRecurrentPairTrs(pair, unfolded);
		assertTrue(argument.getWitness(null).isEmpty());
		RuleTrs missingSecond = new UnfoldedRuleTrsUnit(rules.get(1).getLeft(),
				rules.get(1).getRight(), 0, null, List.of());
		assertTrue(new ArgumentRecurrentPairTrs(pair, composed(rules.get(0), missingSecond))
				.getWitness(trs).isEmpty());
		unfolded.setDerivation(null);
		assertTrue(argument.getWitness(trs).isEmpty());
		unfolded.setDerivation(UnfoldingDerivation.of(rules(FIRST).getFirst()));
		assertTrue(argument.getWitness(trs).isEmpty());
		unfolded.setDerivation(UnfoldingDerivation.input(rules.get(0), new Position(9)));
		assertTrue(argument.getWitness(trs).isEmpty());
		unfolded.setDerivation(UnfoldingDerivation.forward(
				UnfoldingDerivation.of(rules.get(0)), rules.get(1), new Position(9)));
		assertTrue(argument.getWitness(trs).isEmpty());
		List<RuleTrs> wrong = rules("f(X,s(s(s(Y)))) -> f(s(s(X)),s(s(Y)))", SECOND);
		unfolded.setDerivation(UnfoldingDerivation.of(wrong.get(0)));
		assertTrue(argument.getWitness(new Trs("wrong endpoint", List.of(wrong.get(0), rules.get(1)), "FULL")).isEmpty());
		List<RuleTrs> generalized = rules("f(X,s(s(s(Y)))) -> f(s(s(X)),Z)", SECOND);
		unfolded.setDerivation(UnfoldingDerivation.of(generalized.get(0)));
		assertTrue(argument.getWitness(new Trs("extra variable", List.of(generalized.get(0), rules.get(1)), "FULL")).isEmpty());
		unfolded.setDerivation(UnfoldingDerivation.of(rules.get(0)));
		unfolded.getSecond().setDerivation(UnfoldingDerivation.of(rules.get(0)));
		assertTrue(argument.getWitness(trs).isEmpty());
	}

	/**
	 * Ensures endpoint checks preserve variable identity and reject mere
	 * instances of the claimed RHS, rather than matching endpoints separately.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void chainReplayRequiresExactSharedEndpoints() throws IOException {
		List<RuleTrs> rules = rules("f(X,Y) -> g(X,Y)", "h(X) -> h(a)");
		Trs trs = new Trs("sharing", rules, "FULL");
		RuleTrs swapped = rules("f(X,Y) -> g(Y,X)").getFirst();
		assertTrue(UnfoldingDerivation.of(rules.get(0))
				.chain(trs, swapped.getLeft(), swapped.getRight()).isEmpty());
		RuleTrs claimed = rules("h(X) -> h(X)").getFirst();
		assertTrue(UnfoldingDerivation.of(rules.get(1))
				.chain(trs, claimed.getLeft(), claimed.getRight()).isEmpty());
	}

	/**
	 * Covers the real processor, copied dependency pairs and all verbosity
	 * modes, without changing the search when export is enabled.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void processorExportsAtEveryVerbosityWithoutChangingSearch() throws IOException {
		String expected = null;
		Integer generated = null;
		for (boolean requested : List.of(false, true)) {
			for (Verbosity verbosity : Verbosity.values()) {
				List<RuleTrs> rules = rules(FIRST, SECOND);
				Trs trs = new Trs("processor", rules, "FULL");
				DependencyPairProblem problem = new DependencyPairProblem(
						trs, trs.getDependencyGraph().getSCCs().getFirst()).copy();
				AnalysisContext context = new AnalysisContext(verbosity, null, requested);
				var result = new PayetRuleUnfoldingDependencyPairProcessor(new Parameters())
						.run(problem, null, 0, context);
				assertTrue(result.isInfinite());
				Argument argument = result.getProof().getArgument();
				assertInstanceOf(ArgumentRecurrentPairTrs.class, argument);
				if (generated == null) generated = context.getGeneratedRules();
				else assertEquals(generated.intValue(), context.getGeneratedRules());
				expected = checkProcessorWitness(argument, trs, requested, expected);
			}
		}
	}

	/**
	 * Checks optional export and compares its JSON across processor runs.
	 *
	 * @param argument the proof returned by the processor
	 * @param trs the original TRS
	 * @param requested whether provenance was requested
	 * @param expected the previous JSON, or null before the first export
	 * @return the JSON retained for comparison on subsequent runs
	 */
	private static String checkProcessorWitness(
			Argument argument, Trs trs, boolean requested, String expected) {
		if (!requested) {
			assertTrue(argument.getWitness(trs).isEmpty());
			return expected;
		}
		String json = WitnessJson.serialize(argument.getWitness(trs).orElseThrow(), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
		assertFalse(json.contains("^#"));
		if (expected != null) assertEquals(expected, json);
		return json;
	}

	/**
	 * Builds a copied composed triple retaining both derivations.
	 *
	 * @param first the first chain
	 * @param second the second chain
	 * @return the composed triple
	 */
	private static UnfoldedRuleTrsComp composed(RuleTrs first, RuleTrs second) {
		return (UnfoldedRuleTrsComp) UnfoldedRuleTrsComp.getInstances(first.deepCopy(), 0, null,
				second.deepCopy(), List.of(), List.of(), UnfoldingDerivation.of(first)).iterator().next();
	}

	/**
	 * Builds and checks the recurrent pair of two chains in either orientation.
	 *
	 * @param first the first chain
	 * @param second the second chain
	 * @return the accepted pair
	 */
	private static RecurrentPair pair(RuleTrs first, RuleTrs second) {
		RecurrentPair pair = RecurrentPair.tryBuild(first.getLeft(), first.getRight(),
				second.getLeft(), second.getRight());
		assertNotNull(pair);
		return pair;
	}

	/**
	 * Parses rules with distinct variable scopes.
	 *
	 * @param texts the input rules
	 * @return the parsed rules
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> rules(String... texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}

	/**
	 * Replays six passes, using the certificate's symbolic repetition counts
	 * and checking the resulting exponent after every complete pass.
	 *
	 * @param witness the exported witness
	 * @param rules the original rules
	 * @param pair the recurrent-pair parameters
	 * @param focuses the focused result positions, in exported block order
	 * @param positions the precise local action positions for each block
	 * @throws IOException if a term cannot be parsed
	 */
	private static void replay(DerivationWitness witness, List<RuleTrs> rules, RecurrentPair pair,
			List<String> focuses, List<List<String>> positions) throws IOException {
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		assertEquals(2, witness.loop().size());
		ReplayState state = new ReplayState(
				new ParserString().parseTerm(witness.start(), new HashMap<>()), new Position());
		int exponent = 0;
		int delta = pair.getM1() - pair.getN2();
		for (int pass = 0; pass < 6; pass++) {
			int repetitions = (pair.getN4() + exponent - pair.getM2()) / delta;
			state = block(state, witness.loop().get(0), rules, positions.get(0), position(focuses.get(0)));
			for (int i = 0; i < repetitions; i++)
				state = block(state, witness.loop().get(1), rules, positions.get(1), position(focuses.get(1)));
			exponent = (pair.getT().isVariable() ? exponent : 0) + pair.getN3() + pair.getN1() * repetitions;
			Term expected = new ParserString().parseTerm(
					"f(" + tower(exponent) + "," + tower(pair.getM2()) + ")", new HashMap<>());
			assertTrue(expected.deepEquals(state.term().get(state.focus())), "pass " + pass);
		}
	}

	/**
	 * Applies one block at the current focus and moves to its focused result.
	 *
	 * @param state the current term and focus
	 * @param actions the exported block
	 * @param rules the original input rules
	 * @param positions the chosen precise local positions
	 * @param nextFocus the position of the chain result
	 * @return the resulting term and focus
	 */
	private static ReplayState block(ReplayState state, List<WitnessAction> actions,
			List<RuleTrs> rules, List<String> positions, Position nextFocus) {
		assertEquals(positions.size(), actions.size());
		Term current = state.term();
		for (int i = 0; i < actions.size(); i++) {
			WitnessAction action = actions.get(i);
			Position position = state.focus().append(position(positions.get(i)));
			assertTrue(action.position().equals("any") ||
					action.position().equals(WitnessAction.formatPosition(position)));
			RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
			Substitution substitution = new Substitution();
			assertTrue(rule.getLeft().isMoreGeneralThan(current.get(position), substitution));
			current = current.replace(position, rule.getRight().apply(substitution));
		}
		return new ReplayState(current, state.focus().append(nextFocus));
	}

	/**
	 * Renders a unary ground tower for independent expected-state checks.
	 *
	 * @param exponent the number of s symbols
	 * @return s raised to the supplied exponent on z
	 */
	private static String tower(int exponent) {
		return "s(".repeat(exponent) + "z" + ")".repeat(exponent);
	}

	/**
	 * Converts a precise witness position to zero-based indices.
	 *
	 * @param text the serialized position
	 * @return the internal position
	 */
	private static Position position(String text) {
		Position result = new Position();
		if (!text.equals("root"))
			for (String index : text.split("\\.")) result = result.addLast(Integer.parseInt(index) - 1);
		return result;
	}

	/**
	 * A concrete replay state, including the focused recurrent subterm.
	 *
	 * @param term the full term
	 * @param focus the accumulated dependency-pair context position
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record ReplayState(Term term, Position focus) {}
}
