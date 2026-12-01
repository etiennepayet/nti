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
import org.junit.jupiter.params.provider.MethodSource;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechGuardedUnaryCounterGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Replays all guarded counter schemas with independently selected counts and
 * positions. Infinite continuation follows from the producing schema invariant.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class GuardedCounterWitnessTest {
	/**
	 * Supplies both addition forms and zero, adjacent and unequal guard bounds.
	 *
	 * @return the recognized examples
	 */
	private static Stream<Example> examples() {
		List<Example> examples = new ArrayList<>();
		examples.add(new Example("countdown", false, 1, 0, 0));
		for (boolean constructor : List.of(false, true)) {
			examples.add(new Example("signed", constructor, 1, 0, 0));
			examples.add(new Example("comparison", constructor, 1, 0, 0));
			examples.add(new Example("comparison", constructor, 3, 2, 2));
			examples.add(new Example("comparison", constructor, 4, 2, 1));
		}
		return examples.stream();
	}

	/**
	 * Checks export stability, exact blocks and five growing passes in all modes.
	 *
	 * @param example the schema and its bounds
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@MethodSource("examples")
	void replayAtEveryVerbosityAndInputOrder(Example example) throws IOException {
		for (boolean reverse : List.of(false, true)) {
			String expected = null;
			for (Verbosity verbosity : Verbosity.values()) {
				String json = checkExport(example, reverse, verbosity);
				if (expected != null) assertEquals(expected, json);
				expected = json;
			}
		}
	}

	/**
	 * Checks original identities even when the export input is reordered.
	 *
	 * @param example the schema and its bounds
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@MethodSource("examples")
	void originalRuleIdentityDeterminesNumbering(Example example) throws IOException {
		List<RuleTrs> rules = example.rules();
		Argument argument = prove(rules, Verbosity.QUIET);
		assertTrue(argument.getWitness(null).isEmpty());
		Collections.reverse(rules);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", rules, "FULL")).orElseThrow();
		checkBlocks(example, witness, true);
		replay(example, witness, rules);
		Trs foreign = new Trs("foreign", example.rules(), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * Checks one export without changing the original rules or printed proof.
	 *
	 * @param example the schema and its bounds
	 * @param reverse whether to reverse the input rules
	 * @param verbosity the proof verbosity
	 * @return the serialized witness
	 * @throws IOException if parsing fails
	 */
	private static String checkExport(Example example, boolean reverse, Verbosity verbosity) throws IOException {
		List<RuleTrs> rules = example.rules();
		if (reverse) Collections.reverse(rules);
		String before = rules.toString();
		Argument argument = prove(rules, verbosity);
		String certificate = argument.toString();
		Trs trs = new Trs("original", rules, "FULL");
		DerivationWitness witness = argument.getWitness(trs).orElseThrow();
		assertEquals(witness, argument.getWitness(trs).orElseThrow());
		checkBlocks(example, witness, reverse);
		replay(example, witness, rules);
		assertEquals(before, rules.toString());
		assertEquals(certificate, argument.toString());
		return WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
	}

	/**
	 * Runs only the producing technique.
	 *
	 * @param rules the original rules
	 * @param verbosity the proof verbosity
	 * @return the nontermination argument
	 */
	private static Argument prove(List<RuleTrs> rules, Verbosity verbosity) {
		Proof proof = new TechGuardedUnaryCounterGrowth().run(new Trs("guarded", rules, "FULL"),
				new AnalysisContext(verbosity, null, true));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		return proof.getArgument();
	}

	/**
	 * Checks each block, preserving precise guards and arbitrary addition positions.
	 *
	 * @param example the schema and its bounds
	 * @param witness the exported witness
	 * @param reverse whether the input rules are reversed
	 * @throws IOException if rule parsing fails
	 */
	private static void checkBlocks(Example example, DerivationWitness witness, boolean reverse) throws IOException {
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
		int size = example.rules().size();
		List<List<WitnessAction>> expected = example.blocks().stream().map(block -> block.stream()
				.map(a -> new WitnessAction(reverse ? size + 1 - a.ruleNumber() : a.ruleNumber(), a.position()))
				.toList()).toList();
		assertEquals(expected, witness.loop());
	}

	/**
	 * Replays five passes with counts n,1 or 1,n,1 and checks every boundary state.
	 *
	 * @param example the schema and its bounds
	 * @param witness the exported witness
	 * @param rules the original rules
	 * @throws IOException if term parsing fails
	 */
	private static void replay(Example example, DerivationWitness witness, List<RuleTrs> rules) throws IOException {
		Term current = parse(witness.start());
		assertTrue(current.deepEquals(parse(example.state(example.start()))));
		for (int n = example.start(); n < example.start() + 5; n++) {
			List<List<WitnessAction>> blocks = witness.loop();
			if (example.kind().equals("countdown")) {
				for (int i = 0; i < n; i++) current = applyFixed(current, rules, blocks.getFirst());
				current = applyFixed(current, rules, blocks.get(1));
			} else {
				current = applyFixed(current, rules, blocks.getFirst());
				current = add(current, rules, blocks, example, n);
			}
			assertTrue(current.deepEquals(parse(example.state(n + 1))), "n=" + n + ": " + current);
		}
	}

	/**
	 * Evaluates addition at independently chosen positions for either presentation.
	 *
	 * @param current the term after the guards
	 * @param rules the original rules
	 * @param blocks the exported loop blocks
	 * @param example the schema and addition presentation
	 * @param n the current counter
	 * @return the term after addition
	 */
	private static Term add(Term current, List<RuleTrs> rules, List<List<WitnessAction>> blocks,
			Example example, int n) {
		Position position = new Position(1);
		if (example.kind().equals("signed")) position = position.addLast(0);
		for (int i = 0; i < n; i++) {
			current = apply(current, rules, blocks.get(1).getFirst(), position);
			if (example.constructor()) position = position.addLast(0);
		}
		return apply(current, rules, blocks.get(2).getFirst(), position);
	}

	/**
	 * Applies a block containing only precise positions.
	 *
	 * @param current the source term
	 * @param rules the original rules
	 * @param block the action block
	 * @return the rewritten term
	 */
	private static Term applyFixed(Term current, List<RuleTrs> rules, List<WitnessAction> block) {
		for (WitnessAction action : block) {
			Position position = new Position();
			if (!action.position().equals("root"))
				for (String index : action.position().split("[.]"))
					position = position.addLast(Integer.parseInt(index) - 1);
			current = apply(current, rules, action, position);
		}
		return current;
	}

	/**
	 * Applies one action and checks that its advertised position admits this step.
	 *
	 * @param source the source term
	 * @param rules the original rules
	 * @param action the exported action
	 * @param position the selected internal position
	 * @return the rewritten term
	 */
	private static Term apply(Term source, List<RuleTrs> rules, WitnessAction action, Position position) {
		assertTrue(action.position().equals("any") ||
				action.position().equals(WitnessAction.formatPosition(position)));
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(source.get(position), substitution));
		return source.replace(position, rule.getRight().apply(substitution));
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
	 * Builds a numeral independently of the producing technique.
	 *
	 * @param n the numeral value
	 * @return its textual representation
	 */
	private static String numeral(int n) {
		return "s(".repeat(n) + "zero" + ")".repeat(n);
	}

	/**
	 * Parses concise expected actions of the form number@position.
	 *
	 * @param actions the action specifications
	 * @return the expected action block
	 */
	private static List<WitnessAction> actions(String... actions) {
		return Stream.of(actions).map(a -> a.split("@")).map(a ->
				new WitnessAction(Integer.parseInt(a[0]), a[1])).toList();
	}

	/**
	 * Test input with renamed symbols, an unused rule and independent guard bounds.
	 *
	 * @param kind the recognized family
	 * @param constructor whether addition puts the constructor outside the call
	 * @param start the initial counter
	 * @param threshold the strict comparison bound
	 * @param forbidden the excluded counter
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Example(String kind, boolean constructor, int start, int threshold, int forbidden) {
		/**
		 * Builds the original input rules with fresh variable scopes.
		 *
		 * @return the parsed rules
		 * @throws IOException if parsing fails
		 */
		private List<RuleTrs> rules() throws IOException {
			List<String> text = new ArrayList<>(List.of("unused(X) -> X"));
			switch (this.kind) {
				case "countdown" -> text.addAll(List.of(
						"w(ok,X,Y) -> c(gt(X,zero),X,Y)",
						"c(ok,s(X),Y) -> w(gt(Y,zero),X,Y)",
						"c(no,X,Y) -> w(gt(s(Y),zero),s(Y),s(Y))",
						"gt(s(X),zero) -> ok", "gt(zero,X) -> no"));
				case "signed" -> text.addAll(List.of(
						"w(ok,X,Y) -> w(both(nz(Y),positive(X)),minus(X,Y),Y)",
						"nz(neg(s(X))) -> ok", "positive(pos(s(X))) -> ok",
						"both(ok,ok) -> ok", "minus(pos(X),neg(Y)) -> pos(add(X,Y))"));
				case "comparison" -> text.addAll(List.of(
						"w(ok," + "s(".repeat(this.start) + "X" + ")".repeat(this.start) + ") -> w(gt(" +
								"s(".repeat(this.start) + "X" + ")".repeat(this.start) + "," + numeral(this.threshold) +
								"),f(" + "s(".repeat(this.start) + "X" + ")".repeat(this.start) + "))",
						"gt(s(X),s(Y)) -> gt(X,Y)", "gt(s(X),zero) -> ok",
						"f(X) -> choice(neq(X," + numeral(this.forbidden) + "),X)",
						"neq(s(X),s(Y)) -> neq(X,Y)", "neq(s(X),zero) -> ok",
						"choice(ok,X) -> add(X,s(zero))"));
				default -> throw new IllegalArgumentException(this.kind);
			}
			if (!this.kind.equals("countdown")) {
				text.add("add(zero,Y) -> Y");
				text.add(this.constructor ? "add(s(X),Y) -> s(add(X,Y))" : "add(s(X),Y) -> add(X,s(Y))");
			}
			List<RuleTrs> rules = new ArrayList<>();
			for (String rule : text) rules.add(new ParserString().parseTrsRule(rule, new HashMap<>()));
			return rules;
		}

		/**
		 * Builds a phase boundary independently of the producing technique.
		 *
		 * @param n the current counter
		 * @return the ground state text
		 */
		private String state(int n) {
			return switch (this.kind) {
				case "countdown" -> "w(ok," + numeral(n) + "," + numeral(n) + ")";
				case "signed" -> "w(ok,pos(" + numeral(n) + "),neg(s(zero)))";
				default -> "w(ok," + numeral(n) + ")";
			};
		}

		/**
		 * Lists the expected actions in canonical rule order, including zero bounds.
		 *
		 * @return the expected loop blocks
		 */
		private List<List<WitnessAction>> blocks() {
			if (this.kind.equals("countdown")) return List.of(
					actions("2@root", "5@1", "3@root", "5@1"), actions("2@root", "6@1", "4@root", "5@1"));
			if (this.kind.equals("signed")) return List.of(
					actions("2@root", "3@1.1", "4@1.2", "5@1", "6@2"), actions("8@any"), actions("7@any"));
			List<WitnessAction> guards = new ArrayList<>(actions("2@root"));
			for (int i = 0; i < this.threshold; i++) guards.addAll(actions("3@1"));
			guards.addAll(actions("4@1", "5@2"));
			for (int i = 0; i < this.forbidden; i++) guards.addAll(actions("6@2.1"));
			guards.addAll(actions("7@2.1", "8@2"));
			return List.of(guards, actions("10@any"), actions("9@any"));
		}
	}
}
