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
import java.util.Collection;
import java.util.HashMap;
import java.util.List;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.Parameters;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.UnfoldedRuleTrs;
import fr.univreunion.nti.program.trs.dependencypair.DependencyPairCollector;
import fr.univreunion.nti.program.trs.prooftech.dependencypair.DependencyPairProblem;
import fr.univreunion.nti.program.trs.prooftech.dependencypair.processor.PayetRuleUnfoldingDependencyPairProcessor;
import fr.univreunion.nti.program.trs.ruleunfolding.SimpleCycleRegistry;
import fr.univreunion.nti.program.trs.ruleunfolding.comp.UnfoldedRuleTrsComp;
import fr.univreunion.nti.program.trs.ruleunfolding.trans.UnfoldedRuleTrsTrans;
import fr.univreunion.nti.program.trs.ruleunfolding.unit.UnfoldedRuleTrsUnit;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Checks original-rule reconstruction and independently replays exported loops.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class UnfoldingWitnessTest {
	/**
	 * Exercises the forward unification branch through public guided unfolding.
	 *
	 * @throws IOException if a test rule or exported term cannot be parsed
	 */
	@Test
	void forwardGuidedUnificationRetainsProvenance() throws IOException {
		checkGuidedSpecialization("f(X,a) -> f(a,X)", false);
	}

	/**
	 * Exercises the backward branch when the forward branch skips a variable RHS.
	 *
	 * @throws IOException if a test rule or exported term cannot be parsed
	 */
	@Test
	void backwardGuidedUnificationRetainsProvenance() throws IOException {
		checkGuidedSpecialization("f(a,X) -> f(X,a)", true);
	}

	/**
	 * Ensures that specialization never invents missing provenance.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void guidedUnificationWithoutProvenanceRemainsUnexportable() throws IOException {
		for (String text : List.of("f(X,a) -> f(a,X)", "f(a,X) -> f(X,a)")) {
			List<RuleTrs> rules = rules(text);
			Trs trs = new Trs("no provenance", rules, "FULL");
			UnfoldedRuleTrsUnit source = unit(rules.getFirst());
			source.setDerivation(null);
			Parameters parameters = parameters();
			parameters.setVariableUnfolding(true);
			parameters.setVerboseMode(true);
			Proof proof = new AnalysisContext(true, null).createProof();
			Collection<UnfoldedRuleTrs> results = source.unfold(
					parameters, trs, new SimpleCycleRegistry(), 1, proof);
			assertTrue(proof.isSuccess());
			assertNull(results.iterator().next().getDerivation());
			assertTrue(proof.getArgument().getWitness(trs).isEmpty());
		}
	}

	/**
	 * Checks provenance through composed-rule copying and first-rule extraction,
	 * including the context selected by the dependency pair.
	 *
	 * @throws IOException if a test rule or exported term cannot be parsed
	 */
	@Test
	void composedFirstRuleRetainsItsDerivationAfterCopying() throws IOException {
		List<RuleTrs> rules = rules("unused(c) -> c", "f(X) -> box(f(s(X)))");
		Trs trs = new Trs("first component", rules, "FULL");
		RuleTrs pair = new DependencyPairCollector().collectFrom(trs).iterator().next();
		UnfoldedRuleTrsComp composed = (UnfoldedRuleTrsComp) UnfoldedRuleTrsComp.getInstances(
				pair.deepCopy(), 0, null, pair.deepCopy(), List.of(), List.of(),
				UnfoldingDerivation.of(pair)).iterator().next();
		UnfoldedRuleTrsComp copy = composed.deepCopy();
		RuleTrs first = copy.getFirst().deepCopy();
		assertSame(composed.getDerivation(), first.getDerivation());
		assertSame(pair.getDerivation(), copy.getSecond().getDerivation());
		DerivationWitness expected = check(copy.nonTerminationTest(), rules);
		DerivationWitness extracted = UnfoldingDerivation.of(first)
				.witness(trs, first.getLeft().toFunction(), new Position()).orElseThrow();
		assertEquals(expected, extracted);
		assertEquals("1", extracted.loopPrefix());
		assertEquals(List.of(new WitnessAction(2, "root")), extracted.loop().getFirst());
	}

	/**
	 * Checks that conversion of an exhausted transitory triple preserves its
	 * derivation for a later guided rewrite and export.
	 *
	 * @throws IOException if a test rule or exported term cannot be parsed
	 */
	@Test
	void transitoryToUnitConversionRetainsProvenance() throws IOException {
		List<RuleTrs> rules = rules("f(g(X)) -> f(h(X))", "h(X) -> g(X)");
		Trs trs = new Trs("conversion", rules, "FULL");
		RuleTrs source = rules.getFirst().deepCopy();
		UnfoldedRuleTrs transitory = UnfoldedRuleTrsTrans.getUnfoldedInstances(
				source.getLeft(), source.getRight(), 0, null, List.of(), List.of(),
				UnfoldingDerivation.of(source)).iterator().next();
		UnfoldedRuleTrs converted = transitory.unfold(
				parameters(), trs, new SimpleCycleRegistry(), 1, null).iterator().next();
		assertInstanceOf(UnfoldedRuleTrsUnit.class, converted);
		assertSame(transitory.getDerivation(), converted.getDerivation());
		Proof proof = new AnalysisContext(false, null).createProof();
		converted.unfold(parameters(), trs, new SimpleCycleRegistry(), 2, proof);
		DerivationWitness witness = check(proof.getArgument(), rules);
		assertEquals(List.of(new WitnessAction(1, "root"), new WitnessAction(2, "1")),
				witness.loop().getFirst());
	}

	/**
	 * Checks the actual specialization branch, action count, input numbering and
	 * six-pass replay at every verbosity. Unification adds no rewrite action.
	 *
	 * @param text the input rule to specialize
	 * @param backward whether the backward unification branch must be used
	 * @throws IOException if a test rule or exported term cannot be parsed
	 */
	private static void checkGuidedSpecialization(String text, boolean backward) throws IOException {
		String expected = null;
		for (Verbosity verbosity : Verbosity.values()) {
			List<RuleTrs> rules = rules("unused(c) -> c", text);
			Trs trs = new Trs("guided specialization", rules, "FULL");
			UnfoldedRuleTrsUnit source = unit(rules.get(1));
			String before = source.toString();
			AnalysisContext context = new AnalysisContext(verbosity, null, true);
			Parameters parameters = parameters();
			parameters.setVerboseMode(context.isInVerboseMode());
			parameters.setVariableUnfolding(true);
			Proof proof = context.createProof();
			Collection<UnfoldedRuleTrs> results = source.unfold(
					parameters, trs, new SimpleCycleRegistry(), 1, proof);
			assertTrue(proof.isSuccess());
			assertEquals(1, results.size());
			UnfoldedRuleTrs specialized = results.iterator().next();
			assertEquals("f(a,a) -> f(a,a) [unit]", specialized.toString());
			assertSame(source.getDerivation(), specialized.getDerivation());
			assertEquals(before, source.toString());
			if (context.isInVerboseMode()) {
				assertNotNull(specialized.getParent());
				assertSame(source, specialized.getParent().getFather());
				assertNull(specialized.getParent().getMother());
				assertEquals(backward, specialized.getParent().unfoldsLeftSide());
				assertEquals("[0]", specialized.getParent().getPosition().toString());
			} else assertNull(specialized.getParent());
			DerivationWitness witness = check(proof.getArgument(), rules);
			assertEquals("f(a,a)", witness.start());
			assertEquals(List.of(new WitnessAction(2, "root")), witness.loop().getFirst());
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected == null) expected = json;
			else assertEquals(expected, json);
		}
	}

	/**
	 * Checks chronological action order through alternating unfolding directions.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void reconstructMixedForwardAndBackwardUnitUnfoldings() throws IOException {
		List<RuleTrs> rules = rules("unused(c) -> c", "f(a,X) -> h(a,X)",
				"a -> b", "b -> a", "h(b,X) -> f(b,s(X))");
		UnfoldedRuleTrs rule = unit(rules.get(1));
		rule = rule.unfoldForwardsWith(parameters(), rules.get(2).deepCopy(), new Position(0), 1)
				.iterator().next();
		rule = rule.unfoldBackwardsWith(parameters(), rules.get(3).deepCopy(), new Position(0), 2)
				.iterator().next();
		rule = rule.unfoldForwardsWith(parameters(), rules.get(4).deepCopy(), new Position(), 3)
				.iterator().next();
		DerivationWitness witness = check(rule.nonTerminationTest(), rules);
		assertEquals(List.of(new WitnessAction(4, "1"), new WitnessAction(2, "root"),
				new WitnessAction(3, "1"), new WitnessAction(5, "root")), witness.loop().getFirst());
		assertEquals("f(b,_0)", witness.start());
	}

	/**
	 * Checks deep matching and ordinary unification after proof-owned copying.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void exportDeepMatchingAndInstantiatedUnificationArguments() throws IOException {
		List<RuleTrs> deep = rules("f(X) -> box(f(s(X)))");
		DerivationWitness witness = check(UnfoldedRuleTrs.deepMatchAndUnifyTest(unit(deep.getFirst())), deep);
		assertEquals("1", witness.loopPrefix());
		List<RuleTrs> unify = rules("f(X,a) -> f(a,X)");
		witness = check(UnfoldedRuleTrs.shallowMatchAndUnifyTest(unit(unify.getFirst())), unify);
		assertEquals("f(a,a)", witness.start());
	}

	/**
	 * Checks nested dependency-pair contexts and original numbering after copies.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void composeDependencyPairsRestoresBothDiscardedContexts() throws IOException {
		List<RuleTrs> rules = rules("unused(c) -> c", "f(X) -> box(g(X))",
				"g(X) -> wrap(f(s(X)))");
		Trs trs = new Trs("contexts", rules, "FULL");
		List<RuleTrs> pairs = new ArrayList<>(new DependencyPairCollector().collectFrom(trs).toDeque());
		RuleTrs first = pairs.get(0).deepCopy();
		RuleTrs second = pairs.get(1).deepCopy();
		UnfoldedRuleTrs merged = merged(UnfoldedRuleTrsComp.getInstances(
				first, 1, null, second, List.of(), List.of(),
				UnfoldingDerivation.of(first)));
		DerivationWitness witness = check(merged.deepCopy().nonTerminationTest(), rules);
		assertEquals(List.of(new WitnessAction(2, "root"), new WitnessAction(3, "1")),
				witness.loop().getFirst());
		assertEquals("1.1", witness.loopPrefix());
	}

	/**
	 * Checks that composed triples unfold the first RHS forwards and the second
	 * LHS backwards, lifting either operation under the first DP's context.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void composedTriplesLiftForwardAndBackwardSteps() throws IOException {
		for (boolean backward : List.of(false, true)) {
			List<RuleTrs> rules = rules("f(X) -> box(g(h(X)))",
					"g(s(X)) -> wrap(f(X))", "h(X) -> s(X)");
			List<RuleTrs> pairs = new ArrayList<>(new DependencyPairCollector()
					.collectFrom(new Trs("composed", rules, "FULL")).toDeque());
			RuleTrs first = pairs.get(0).deepCopy();
			RuleTrs second = pairs.stream().filter(r ->
					r.getLeft().toFunction().getRootSymbol() == rules.get(1).getLeft().getRootSymbol())
					.findFirst().orElseThrow().deepCopy();
			UnfoldedRuleTrsComp composed = (UnfoldedRuleTrsComp) UnfoldedRuleTrsComp.getInstances(
					first, 0, null, second, List.of(), List.of(),
					UnfoldingDerivation.of(first)).iterator().next();
			Collection<UnfoldedRuleTrs> results = backward ?
					composed.unfoldBackwardsWith(parameters(), rules.get(2), new Position(0), 1) :
					composed.unfoldForwardsWith(parameters(), rules.get(2), new Position(0), 1);
			DerivationWitness witness = check(merged(results).nonTerminationTest(), rules);
			assertEquals(List.of(new WitnessAction(1, "root"), new WitnessAction(3, "1.1"),
					new WitnessAction(2, "1")), witness.loop().getFirst());
			assertEquals("1.1", witness.loopPrefix());
		}
	}

	/**
	 * Checks context propagation through real processor copies in all verbosity
	 * modes, and keeps provenance optional when no witness was requested.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void processorExportsTheSameWitnessAtEveryVerbosity() throws IOException {
		String expected = null;
		Integer generated = null;
		for (boolean requested : List.of(false, true)) {
			for (Verbosity verbosity : Verbosity.values()) {
				List<RuleTrs> rules = rules("f(X) -> box(g(X))", "g(X) -> wrap(f(s(X)))");
				Trs trs = new Trs("processor", rules, "FULL");
				DependencyPairProblem problem = new DependencyPairProblem(
						trs, trs.getDependencyGraph().getSCCs().getFirst()).copy();
				AnalysisContext context = new AnalysisContext(verbosity, null, requested);
				var result = new PayetRuleUnfoldingDependencyPairProcessor(new Parameters())
						.run(problem, null, 0, context);
				assertTrue(result.isInfinite());
				if (generated == null) generated = context.getGeneratedRules();
				else assertEquals(generated.intValue(), context.getGeneratedRules());
				Argument argument = result.getProof().getArgument();
				if (requested) {
					String json = WitnessJson.serialize(check(argument, rules), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
					if (expected == null) expected = json;
					else assertEquals(expected, json);
				} else assertTrue(argument.getWitness(trs).isEmpty());
			}
		}
	}

	/**
	 * Checks conservative refusal when provenance is absent, foreign, or does not
	 * describe a symbolic loop, even if a finite rewrite can be replayed.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void refuseMissingOrInvalidProvenance() throws IOException {
		List<RuleTrs> rules = rules("f(a) -> f(b)");
		Trs trs = new Trs("invalid", rules, "FULL");
		assertTrue(UnfoldingDerivation.of(rules.getFirst())
				.witness(trs, rules.getFirst().getLeft(), new Position()).isEmpty());
		List<RuleTrs> loop = rules("f(X) -> f(s(X))");
		UnfoldedRuleTrsUnit missing = unit(loop.getFirst());
		missing.setDerivation(null);
		assertTrue(missing.nonTerminationTest().getWitness(new Trs("missing", loop, "FULL")).isEmpty());
		assertTrue(unit(loop.getFirst()).nonTerminationTest().getWitness(trs).isEmpty());
		UnfoldingDerivation wrongPosition = UnfoldingDerivation.forward(
				UnfoldingDerivation.of(loop.getFirst()), rules.getFirst(), new Position(8));
		List<RuleTrs> combined = List.of(loop.getFirst(), rules.getFirst());
		assertTrue(wrongPosition.witness(new Trs("bad position", combined, "FULL"),
				loop.getFirst().getLeft(), new Position()).isEmpty());
	}

	/**
	 * Checks that instantiating a variable position retains the preceding rule.
	 *
	 * @throws IOException if a test rule cannot be parsed
	 */
	@Test
	void reconstructVariablePositionUnfolding() throws IOException {
		List<RuleTrs> rules = rules("f(X) -> g(X)", "a -> b", "g(b) -> f(a)");
		Parameters parameters = parameters();
		parameters.setVariableUnfolding(true);
		UnfoldedRuleTrs rule = unit(rules.getFirst()).unfoldForwardsWith(
				parameters, rules.get(1), new Position(0), 1).iterator().next();
		rule = rule.unfoldForwardsWith(parameters, rules.get(2), new Position(), 2).iterator().next();
		assertEquals("f(a)", check(rule.nonTerminationTest(), rules).start());
	}

	/**
	 * Builds witness-enabled parameters and checks that copying retains the flag.
	 *
	 * @return parameters for the direct unfolding tests
	 */
	private static Parameters parameters() {
		Parameters parameters = new Parameters();
		parameters.setWitnessRequested(true);
		assertTrue(parameters.copy().isWitnessRequested());
		return parameters;
	}

	/**
	 * Seeds a unit rule with the provenance of its source.
	 *
	 * @param source an original rule
	 * @return the independently copied unit rule
	 */
	private static UnfoldedRuleTrsUnit unit(RuleTrs source) {
		RuleTrs copy = source.deepCopy();
		UnfoldedRuleTrsUnit rule = new UnfoldedRuleTrsUnit(
				copy.getLeft(), copy.getRight(), 0, null, List.of());
		rule.setDerivation(UnfoldingDerivation.of(source));
		return rule;
	}

	/**
	 * Selects the merged transitory triple from a factory result.
	 *
	 * @param rules the composed and possibly merged triples
	 * @return the transitory triple
	 */
	private static UnfoldedRuleTrs merged(Collection<UnfoldedRuleTrs> rules) {
		return rules.stream().filter(UnfoldedRuleTrsTrans.class::isInstance).findFirst().orElseThrow();
	}

	/**
	 * Parses rules using distinct variable scopes.
	 *
	 * @param texts the rule texts in input order
	 * @return the parsed rules
	 * @throws IOException if a test rule cannot be parsed
	 */
	private static List<RuleTrs> rules(String... texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}

	/**
	 * Exports and independently replays six passes with accumulated prefixes.
	 *
	 * @param argument the produced proof argument
	 * @param rules the original input rules
	 * @return the replayed witness
	 * @throws IOException if the exported starting term cannot be parsed
	 */
	private static DerivationWitness check(Argument argument, List<RuleTrs> rules) throws IOException {
		assertNotNull(argument);
		String before = rules.toString();
		DerivationWitness witness = argument.getWitness(new Trs("replay", rules, "FULL")).orElseThrow();
		assertTrue(witness.stem().isEmpty());
		assertEquals(1, witness.loop().size());
		Term current = new ParserString().parseTerm(witness.start(), new HashMap<>());
		Position prefix = new Position();
		for (int pass = 0; pass < 6; pass++) {
			for (WitnessAction action : witness.loop().getFirst()) {
				RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
				Position position = prefix.append(position(action.position()));
				Substitution substitution = new Substitution();
				assertTrue(rule.getLeft().isMoreGeneralThan(current.get(position), substitution));
				current = current.replace(position, rule.getRight().apply(substitution));
			}
			prefix = prefix.append(position(witness.loopPrefix()));
		}
		assertEquals(before, rules.toString());
		return witness;
	}

	/**
	 * Converts a precise serialized position to internal child indices.
	 *
	 * @param text the witness position
	 * @return the internal position
	 */
	private static Position position(String text) {
		Position result = new Position();
		if (!text.equals("root"))
			for (String index : text.split("\\.")) result = result.addLast(Integer.parseInt(index) - 1);
		return result;
	}
}
