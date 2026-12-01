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

package fr.univreunion.nti.program.trs.patternunfolding;

import static org.junit.jupiter.api.Assertions.*;

import java.io.BufferedReader;
import java.io.IOException;
import java.io.InputStreamReader;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.Timeout;

import fr.univreunion.nti.parse.ari.ParserAri;
import fr.univreunion.nti.parse.ari.ScannerAri;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.patternunfolding.patternproducer.CorrectPatternRuleTrsProducer;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.OriginalTrsRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Function;
import fr.univreunion.nti.term.FunctionSymbol;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;
import fr.univreunion.nti.term.pattern.simple.SimplePatternTerm;

/**
 * Checks EEG pattern witnesses against independent substitution instantiation
 * and original-rule rewriting, including affine repetition counts.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
@Timeout(30)
class PatternRuleTrsEegWitnessTest {
	/**
	 * Replays additive and exponential counter growth over several complete passes.
	 * No symbolic exporter helper is used by the concrete rewriting interpreter.
	 *
	 * @throws IOException if an input fixture cannot be parsed
	 */
	@Test
	void exportsSevenBenchmarksAndReplaysTheirIncreasingCounts() throws IOException {
		for (String name : List.of("ex1_2", "ex1_3", "ex3_3", "ex3_4", "ex5_1", "ex5_2", "ex5_3")) {
			Trs original = benchmark(name);
			PatternRuleTrs pattern = prove(original.copy(null));
			String before = pattern.toString();
			DerivationWitness witness = PatternRuleTrsWitness.extract(pattern, original).orElseThrow();
			assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
			assertEquals("root", witness.loopPrefix());
			assertTrue(witness.stem().isEmpty());
			Term current = instance(pattern.getLeft(), 1);
			assertEquals(current.toString(), witness.start(), name);
			int n = 1;
			for (int pass = 0; pass < 4; pass++) {
				assertTrue(current.deepEquals(instance(pattern.getLeft(), n)), name);
				List<WitnessAction> actions = new ArrayList<>();
				for (var step : pattern.getProvenance().stepsAt(n).orElseThrow()) {
					RuleTrs rule = step.rule().deepCopy();
					Substitution match = new Substitution();
					assertTrue(rule.getLeft().isMoreGeneralThan(current.get(step.position()), match), name);
					current = current.replace(step.position(), rule.getRight().apply(match));
					actions.add(new WitnessAction(OriginalTrsRules.numberOf(original, step.rule()), "any"));
				}
				assertEquals(expandBlocks(witness, pattern, n), actions, name);
				assertTrue(current.deepEquals(instance(pattern.getRight(), n)), name);
				n = name.startsWith("ex1") ? n + 1 : 2 * n + 1;
				assertTrue(current.deepEquals(instance(pattern.getLeft(), n)), name);
			}
			assertEquals(before, pattern.toString());
		}
	}

	/**
	 * Preserves source identities through working copies, extraction and renumbering.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void preservesCopiesNumberingAndRejectsForeignOrigins() throws IOException {
		Trs original = benchmark("ex1_2");
		PatternRuleTrs pattern = prove(original.copy(null));
		assertEquals(2, pattern.getLeft().getArity());
		assertTrue(pattern.getNonTerminationCertificate().isEmpty());
		DerivationWitness expected = PatternRuleTrsWitness.extract(pattern, original).orElseThrow();
		assertEquals(List.of(1, 4, 2, 6, 8, 7, 5, 8, 7), expected.loop().stream()
				.map(block -> block.getFirst().ruleNumber()).toList());
		List<RuleTrs> reverse = new ArrayList<>();
		original.forEach(reverse::add);
		Collections.reverse(reverse);
		Trs reordered = new Trs("reordered", reverse, "FULL");
		for (PatternRuleTrs copy : List.of(pattern.deepCopy(), pattern.deepCopy(new HashMap<>()))) {
			assertEquals(expected, PatternRuleTrsWitness.extract(copy, original).orElseThrow());
			DerivationWitness renumbered = PatternRuleTrsWitness.extract(copy, reordered).orElseThrow();
			assertEquals(expected.loop().stream().map(block -> original.size() + 1 - block.getFirst().ruleNumber()).toList(),
					renumbered.loop().stream().map(block -> block.getFirst().ruleNumber()).toList());
		}
		Trs foreign = benchmark("ex1_2");
		assertThrows(IllegalArgumentException.class, () -> PatternRuleTrsWitness.extract(pattern, foreign));
	}

	/**
	 * Refuses missing or inconsistent provenance even when the endpoints prove growth.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void refusesAlteredProvenanceAndPreservesInterruption() throws IOException {
		Trs original = benchmark("ex1_2");
		PatternRuleTrs pattern = prove(original);
		for (PatternRuleTrsProvenance history : List.of(
				PatternRuleTrsProvenance.unavailable("missing"),
				PatternRuleTrsProvenance.shifted(pattern.getProvenance(), 1),
				PatternRuleTrsProvenance.fixed(pattern.getProvenance(), 0))) {
			PatternRuleTrs forged = PatternRuleTrs.tryBuild(pattern.getLeft(), pattern.getRight(), 0, history);
			assertTrue(PatternRuleTrsWitness.extract(forged, original).isEmpty());
		}
		Thread.currentThread().interrupt();
		try { assertTrue(PatternRuleTrsWitness.extract(pattern, original).isEmpty()); }
		finally { assertTrue(Thread.interrupted()); }
		assertTrue(PatternRuleTrsWitness.extract(pattern, original).isPresent());
	}

	/**
	 * Leaves coupled counters unavailable when their common diagonal cannot chain.
	 *
	 * @throws IOException if parsing fails
	 */
	@Test
	void refusesTwoCountersWithoutAnInvariantDiagonal() throws IOException {
		Trs original = benchmark("ex2_1");
		PatternRuleTrs pattern = prove(original);
		assertNotNull(pattern.getNonTerminatingTerm());
		assertTrue(PatternRuleTrsWitness.extract(pattern, original).isEmpty());
	}

	/**
	 * Instantiates every pumping substitution at the common index, then closes.
	 *
	 * @param side the pattern side to instantiate independently
	 * @param n the common nonnegative parameter
	 * @return the ground instance with residual variables mapped to zero
	 */
	private static Term instance(SimplePatternTerm side, int n) {
		SimplePatternTerm copy = side.deepCopy();
		Term term = copy.getBaseTerm();
		int component = 0;
		for (Substitution substitution : copy.getPatternSubstitution()) {
			int repetitions = component++ < copy.getArity() ? n : 1;
			for (int i = 0; i < repetitions; i++) term = term.apply(substitution);
		}
		return term.replaceVariables(new Function(FunctionSymbol.intern("0", 0), List.of()));
	}

	/**
	 * Instantiates exported singleton blocks using the independently checked phases.
	 *
	 * @param witness the exported sequence of singleton blocks
	 * @param pattern the source pattern carrying affine phase counts
	 * @param n the current common index
	 * @return the original actions denoted by one loop pass
	 */
	private static List<WitnessAction> expandBlocks(DerivationWitness witness, PatternRuleTrs pattern, int n) {
		List<WitnessAction> result = new ArrayList<>();
		int block = 0;
		for (var phase : pattern.getProvenance().phases().orElseThrow()) {
			int count = phase.multiplier() * n + phase.offset();
			for (int i = 0; i < phase.rules().size(); i++) {
				int repetitions = i == phase.rules().size() - 1 ? 1 : count;
				if (phase.fixed() && repetitions == 0) continue;
				List<WitnessAction> actions = witness.loop().get(block++);
				assertEquals(1, actions.size());
				for (int k = 0; k < repetitions; k++) result.addAll(actions);
			}
		}
		assertEquals(witness.loop().size(), block);
		return result;
	}

	/**
	 * Finds the first pattern proof in bounded unfolding of the complete TRS.
	 *
	 * @param trs the original or working TRS
	 * @return the first nontermination pattern
	 */
	private static PatternRuleTrs prove(Trs trs) {
		Trs working = trs.copy(null);
		var correct = CorrectPatternRuleTrsCollector.collectFrom(working);
		List<PatternRuleTrs> current = new ArrayList<>();
		working.forEach(rule -> current.add(CorrectPatternRuleTrsProducer.buildTrivialPatternRule(rule)));
		for (int iteration = 1; iteration <= 8; iteration++) {
			List<PatternRuleTrs> next = new ArrayList<>();
			for (PatternRuleTrs source : current) {
				for (PatternRuleTrs result : source.unfold(correct, iteration, null)) {
					if (result.getNonTerminatingTerm() != null) return result;
					next.add(result);
				}
			}
			assertTrue(next.size() < 2000);
			current.clear();
			current.addAll(next);
		}
		return fail("No pattern proof within eight iterations");
	}

	/**
	 * Reads one exact ARI benchmark fixture.
	 *
	 * @param example the Emmes example suffix
	 * @return the parsed TRS with original input identities
	 * @throws IOException if reading or parsing fails
	 */
	private static Trs benchmark(String example) throws IOException {
		String name = "emmes-nonloop-" + example + ".ari";
		try (var input = PatternRuleTrsEegWitnessTest.class.getResourceAsStream("/trs-eeg-witness/" + name)) {
			assertNotNull(input);
			return (Trs) new ParserAri(name, new ScannerAri(new BufferedReader(
					new InputStreamReader(input, StandardCharsets.UTF_8)))).parse();
		}
	}
}
