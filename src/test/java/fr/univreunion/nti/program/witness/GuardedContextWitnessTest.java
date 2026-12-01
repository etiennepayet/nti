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
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.stream.Stream;

import org.junit.jupiter.params.ParameterizedTest;
import org.junit.jupiter.params.provider.ValueSource;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechGuardedContextGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Independently replays guarded context growth through five complete cycles,
 * including multiple core phases and non-root steps inside local paths.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class GuardedContextWitnessTest {
	/**
	 * Checks export stability, exact blocks and growing cycles in every mode.
	 *
	 * @param kind the single-phase, multi-phase or nested-path example
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@ValueSource(strings = {"single", "multi", "nested"})
	void replayEveryMode(String kind) throws IOException {
		Example example = example(kind);
		String expected = null;
		for (Verbosity verbosity : Verbosity.values()) {
			String before = example.rules().toString();
			Argument argument = prove(example.rules(), verbosity);
			String certificate = argument.toString();
			Trs original = new Trs("original", example.rules(), "FULL");
			DerivationWitness witness = argument.getWitness(original).orElseThrow();
			assertEquals(witness, argument.getWitness(original).orElseThrow());
			checkBlocks(example, witness, false);
			replay(example, witness, example.rules());
			assertEquals(before, example.rules().toString());
			assertEquals(certificate, argument.toString());
			String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
			if (expected != null) assertEquals(expected, json);
			expected = json;
		}
	}

	/**
	 * Checks numbering after reordering, and refuses missing local or shell rules.
	 *
	 * @param kind the example
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@ValueSource(strings = {"single", "multi", "nested"})
	void requireOriginalRulesAndSupportReordering(String kind) throws IOException {
		Example example = example(kind);
		Argument argument = prove(example.rules(), Verbosity.QUIET);
		assertTrue(argument.getWitness(null).isEmpty());
		Trs foreign = new Trs("foreign", example(kind).rules(), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
		for (int i = 1; i < example.rules().size(); i++) {
			List<RuleTrs> missing = new ArrayList<>(example.rules());
			missing.remove(i);
			Trs incomplete = new Trs("missing", missing, "FULL");
			assertThrows(IllegalArgumentException.class, () -> argument.getWitness(incomplete));
		}
		List<RuleTrs> reversed = new ArrayList<>(example.rules());
		Collections.reverse(reversed);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", reversed, "FULL")).orElseThrow();
		checkBlocks(example, witness, true);
		replay(example, witness, reversed);
	}

	/**
	 * Runs the producing technique without other proof searches.
	 *
	 * @param rules the original rules
	 * @param verbosity the proof verbosity
	 * @return the nontermination argument
	 */
	private static Argument prove(List<RuleTrs> rules, Verbosity verbosity) {
		Proof proof = new TechGuardedContextGrowth().run(new Trs("context", rules, "FULL"),
				new AnalysisContext(verbosity, null, true));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		return proof.getArgument();
	}

	/**
	 * Checks all eight blocks per edge and the original numbering of every action.
	 *
	 * @param example the independent expected certificate
	 * @param witness the exported witness
	 * @param reverse whether the export input is reversed
	 */
	private static void checkBlocks(Example example, DerivationWitness witness, boolean reverse) {
		List<List<WitnessAction>> expected = new ArrayList<>();
		int shell = example.shellStart();
		for (Phase phase : example.phases()) {
			expected.add(arbitrary(phase.active()));
			expected.add(List.of(new WitnessAction(shell + 2, "any")));
			expected.add(List.of(new WitnessAction(shell + 4, "root")));
			expected.add(List.of(new WitnessAction(shell, "any")));
			expected.add(arbitrary(phase.proper()));
			expected.add(List.of(new WitnessAction(shell + 1, "any")));
			expected.add(List.of(new WitnessAction(shell + 5, "root")));
			expected.add(List.of(new WitnessAction(shell + 3, "any")));
		}
		if (reverse) expected = expected.stream().map(block -> block.stream().map(a ->
				new WitnessAction(example.rules().size() + 1 - a.ruleNumber(), a.position())).toList()).toList();
		assertEquals(expected, witness.loop());
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
	}

	/**
	 * Converts independently specified local actions to their exported positions.
	 *
	 * @param local the local actions with precise positions
	 * @return the expected arbitrary-position actions
	 */
	private static List<WitnessAction> arbitrary(List<WitnessAction> local) {
		return local.stream().map(a -> new WitnessAction(a.ruleNumber(), "any")).toList();
	}

	/**
	 * Replays five cycles, including zero transport at depth zero and the final
	 * extra active transport. Each cycle adds exactly one outer constructor.
	 *
	 * @param example the expected local paths and initial core
	 * @param witness the exported witness
	 * @param rules the original rules in export order
	 * @throws IOException if parsing fails
	 */
	private static void replay(Example example, DerivationWitness witness, List<RuleTrs> rules) throws IOException {
		Term current = parse(witness.start());
		assertTrue(current.deepEquals(parse(state(example.core(), 0))));
		for (int depth = 0; depth < 5; depth++) {
			for (int phase = 0; phase < example.phases().size(); phase++) {
				List<List<WitnessAction>> blocks = witness.loop().subList(8 * phase, 8 * phase + 8);
				int activeCount = depth + (phase == example.phases().size() - 1 ? 1 : 0);
				current = replayPhase(current, rules, blocks, example.phases().get(phase), depth, activeCount);
			}
			assertTrue(current.deepEquals(parse(state(example.core(), depth + 1))), current.toString());
		}
	}

	/**
	 * Executes one core phase with explicit moving transport positions.
	 *
	 * @param term the phase source
	 * @param rules the original rules
	 * @param blocks the eight exported blocks
	 * @param phase the independently specified local paths
	 * @param depth the outer pumping depth
	 * @param activeCount the final inward transport count
	 * @return the next phase boundary
	 */
	private static Term replayPhase(Term term, List<RuleTrs> rules, List<List<WitnessAction>> blocks,
			Phase phase, int depth, int activeCount) {
		term = local(term, rules, blocks.get(0), phase.active(), depth);
		for (int i = depth; i > 0; i--)
			term = apply(term, rules, blocks.get(1).getFirst(), zeros(i));
		term = apply(term, rules, blocks.get(2).getFirst(), new Position());
		for (int i = 1; i <= depth; i++)
			term = apply(term, rules, blocks.get(3).getFirst(), zeros(i));
		term = local(term, rules, blocks.get(4), phase.proper(), depth);
		for (int i = depth; i > 0; i--)
			term = apply(term, rules, blocks.get(5).getFirst(), zeros(i));
		term = apply(term, rules, blocks.get(6).getFirst(), new Position());
		for (int i = 1; i <= activeCount; i++)
			term = apply(term, rules, blocks.get(7).getFirst(), zeros(i));
		return term;
	}

	/**
	 * Executes a local path below the guard and the pumping context.
	 *
	 * @param term the source term
	 * @param rules the original rules
	 * @param actions the exported block
	 * @param local the independent precise local actions
	 * @param depth the outer pumping depth
	 * @return the rewritten term
	 */
	private static Term local(Term term, List<RuleTrs> rules, List<WitnessAction> actions,
			List<WitnessAction> local, int depth) {
		assertEquals(local.size(), actions.size());
		for (int i = 0; i < actions.size(); i++) {
			Position position = zeros(depth + 1);
			String suffix = local.get(i).position();
			if (!suffix.equals("root"))
				for (String index : suffix.split("[.]")) position = position.addLast(Integer.parseInt(index) - 1);
			term = apply(term, rules, actions.get(i), position);
		}
		return term;
	}

	/**
	 * Applies an exported action at a permitted position using an independent match.
	 *
	 * @param term the source term
	 * @param rules the original rules
	 * @param action the exported action
	 * @param position the selected internal position
	 * @return the rewritten term
	 */
	private static Term apply(Term term, List<RuleTrs> rules, WitnessAction action, Position position) {
		assertTrue(action.position().equals("any") || action.position().equals(WitnessAction.formatPosition(position)));
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(term.get(position), substitution));
		return term.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Builds a unary-context position.
	 *
	 * @param depth the position length
	 * @return the zero-based position
	 */
	private static Position zeros(int depth) {
		Position position = new Position();
		for (int i = 0; i < depth; i++) position = position.addLast(0);
		return position;
	}

	/**
	 * Renders a cycle boundary independently of the producing certificate.
	 *
	 * @param core the initial ground core
	 * @param depth the pumping depth
	 * @return the expected term text
	 */
	private static String state(String core, int depth) {
		return "top(" + "s(".repeat(depth) + "work(" + core + ")" + ")".repeat(depth) + ")";
	}

	/**
	 * Parses a ground term.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if parsing fails
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Parses independent expected rule numbers and precise local positions.
	 *
	 * @param specs the number@position specifications
	 * @return the local action list
	 */
	private static List<WitnessAction> steps(String... specs) {
		return Stream.of(specs).map(s -> s.split("@")).map(s ->
				new WitnessAction(Integer.parseInt(s[0]), s[1])).toList();
	}

	/**
	 * Builds examples with an unused first rule and the six transport rules last.
	 *
	 * @param kind the example to construct
	 * @return the original rules and independent expected paths
	 * @throws IOException if parsing fails
	 */
	private static Example example(String kind) throws IOException {
		List<String> text = new ArrayList<>(List.of("unused(X) -> X"));
		List<Phase> phases;
		String core = "a";
		switch (kind) {
			case "single" -> {
				text.addAll(List.of("work(a) -> mark(s(a))", "proper(a) -> ok(a)"));
				phases = List.of(new Phase(steps("2@root"), steps("4@root", "3@1", "5@root")));
			}
			case "multi" -> {
				text.addAll(List.of("work(a) -> mark(b)", "proper(b) -> ok(b)",
						"work(b) -> mark(s(a))", "proper(a) -> ok(a)"));
				phases = List.of(new Phase(steps("2@root"), steps("3@root")),
						new Phase(steps("4@root"), steps("6@root", "5@1", "7@root")));
			}
			case "nested" -> {
				core = "pair(a,b)";
				text.addAll(List.of("work(pair(a,b)) -> work(pair(a,step(b)))", "step(b) -> c",
						"work(pair(a,c)) -> mark(s(pair(a,b)))", "proper(pair(a,b)) -> ok(pair(a,b))"));
				phases = List.of(new Phase(steps("2@root", "3@1.2", "4@root"),
						steps("6@root", "5@1", "7@root")));
			}
			default -> throw new IllegalArgumentException(kind);
		}
		int shellStart = text.size() + 1;
		text.addAll(List.of("proper(s(X)) -> s(proper(X))", "s(ok(X)) -> ok(s(X))",
				"s(mark(X)) -> mark(s(X))", "work(s(X)) -> s(work(X))",
				"top(mark(X)) -> top(proper(X))", "top(ok(X)) -> top(work(X))"));
		List<RuleTrs> rules = new ArrayList<>();
		for (String rule : text) rules.add(new ParserString().parseTrsRule(rule, new HashMap<>()));
		return new Example(rules, phases, core, shellStart);
	}

	/**
	 * Independent expected paths for one core phase.
	 *
	 * @param active the active-to-marked local steps
	 * @param proper the proper-to-ok local steps
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Phase(List<WitnessAction> active, List<WitnessAction> proper) {}

	/**
	 * Test system and independently specified certificate.
	 *
	 * @param rules the original rules
	 * @param phases the core phases in order
	 * @param core the initial ground core
	 * @param shellStart the first shell rule's one-based number
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Example(List<RuleTrs> rules, List<Phase> phases, String core, int shellStart) {}
}
