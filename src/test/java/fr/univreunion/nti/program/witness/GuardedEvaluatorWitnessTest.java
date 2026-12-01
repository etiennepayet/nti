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
import fr.univreunion.nti.program.trs.prooftech.TechGuardedEvaluatorGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Replays guarded evaluator witnesses through five growing phases. Counts and
 * positions are chosen independently; infinite validity follows from the schemas.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class GuardedEvaluatorWitnessTest {
	/**
	 * Checks exact blocks, replay and stable JSON in every mode and input order.
	 *
	 * @param kind the schema, including shared or distinct doubling predicates
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@ValueSource(strings = {"natural", "generated", "doubling", "shared"})
	void exportAndReplayEveryMode(String kind) throws IOException {
		for (boolean reverse : List.of(false, true)) {
			String expected = null;
			for (Verbosity verbosity : Verbosity.values()) {
				String json = checkExport(kind, reverse, verbosity);
				if (expected != null) assertEquals(expected, json);
				expected = json;
			}
		}
	}

	/**
	 * Checks identity-based numbering, including rules unused in the first phase.
	 *
	 * @param kind the schema
	 * @throws IOException if parsing fails
	 */
	@ParameterizedTest
	@ValueSource(strings = {"natural", "generated", "doubling", "shared"})
	void exportRequiresOriginalRecursiveRules(String kind) throws IOException {
		List<RuleTrs> rules = rules(kind);
		Argument argument = prove(rules, Verbosity.QUIET);
		assertTrue(argument.getWitness(null).isEmpty());
		List<RuleTrs> missing = new ArrayList<>(rules);
		int recursiveIndex = switch (kind) {
			case "natural" -> 5;
			case "generated" -> 3;
			default -> 2;
		};
		missing.remove(recursiveIndex);
		Trs incomplete = new Trs("missing recursive rule", missing, "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(incomplete));
		Trs foreign = new Trs("foreign", rules(kind), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
		Collections.reverse(rules);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", rules, "FULL")).orElseThrow();
		checkBlocks(kind, witness, rules.size(), true);
		replay(kind, witness, rules);
	}

	/**
	 * Verifies export preserves the original rules and the printed proof.
	 *
	 * @param kind the schema
	 * @param reverse whether to reverse the input order
	 * @param verbosity the proof verbosity
	 * @return the serialized witness
	 * @throws IOException if parsing fails
	 */
	private static String checkExport(String kind, boolean reverse, Verbosity verbosity) throws IOException {
		List<RuleTrs> rules = rules(kind);
		if (reverse) Collections.reverse(rules);
		String before = rules.toString();
		Argument argument = prove(rules, verbosity);
		String certificate = argument.toString();
		Trs original = new Trs("original", rules, "FULL");
		DerivationWitness witness = argument.getWitness(original).orElseThrow();
		assertEquals(witness, argument.getWitness(original).orElseThrow());
		checkBlocks(kind, witness, rules.size(), reverse);
		replay(kind, witness, rules);
		assertEquals(before, rules.toString());
		assertEquals(certificate, argument.toString());
		return WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
	}

	/**
	 * Runs the producing technique directly.
	 *
	 * @param rules the original rules
	 * @param verbosity the proof verbosity
	 * @return the nontermination argument
	 */
	private static Argument prove(List<RuleTrs> rules, Verbosity verbosity) {
		Proof proof = new TechGuardedEvaluatorGrowth().run(new Trs("evaluator", rules, "FULL"),
				new AnalysisContext(verbosity, null, true));
		assertEquals(Proof.ProofResult.NO, proof.getResult());
		return proof.getArgument();
	}

	/**
	 * Checks every singleton block, including initially unused recursion.
	 *
	 * @param kind the schema
	 * @param witness the exported witness
	 * @param size the original rule count
	 * @param reverse whether input rules are reversed
	 */
	private static void checkBlocks(String kind, DerivationWitness witness, int size, boolean reverse) {
		String[] specs = switch (kind) {
			case "natural" -> new String[] {"2@root", "4@any", "6@any", "7@any", "5@any", "8@any", "3@root"};
			case "generated" -> new String[] {"2@root", "4@any", "5@any", "6@1", "7@1", "3@root"};
			case "doubling" -> new String[] {"2@root", "3@1", "4@1", "5@2", "6@2", "7@any", "8@any"};
			default -> new String[] {"2@root", "3@1", "4@1", "3@2", "4@2", "5@any", "6@any"};
		};
		List<List<WitnessAction>> expected = Stream.of(specs).map(s -> s.split("@")).map(s -> {
			int number = Integer.parseInt(s[0]);
			return List.of(new WitnessAction(reverse ? size + 1 - number : number, s[1]));
		}).toList();
		assertEquals(expected, witness.loop());
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertTrue(witness.stem().isEmpty());
		assertEquals("root", witness.loopPrefix());
	}

	/**
	 * Checks five phases, starting with zero counts for the unused recursive blocks.
	 *
	 * @param kind the schema
	 * @param witness the exported witness
	 * @param rules the original rules
	 * @throws IOException if parsing fails
	 */
	private static void replay(String kind, DerivationWitness witness, List<RuleTrs> rules) throws IOException {
		Term current = parse(witness.start());
		assertTrue(current.deepEquals(parse(state(kind, 0))));
		List<WitnessAction> actions = witness.loop().stream().map(List::getFirst).toList();
		for (int n = 0; n < 5; n++) {
			current = switch (kind) {
				case "natural" -> naturalPass(current, rules, actions, n);
				case "generated" -> generatedPass(current, rules, actions, n);
				default -> doublingPass(current, rules, actions, n);
			};
			assertTrue(current.deepEquals(parse(state(kind, n + 1))), "phase " + n + ": " + current);
		}
	}

	/**
	 * Expands all list guards before normalizing elements and collapsing conjunctions.
	 *
	 * @param term the source state
	 * @param rules the original rules
	 * @param actions the seven exported actions
	 * @param n the head of the list [n,...,0]
	 * @return the next state
	 */
	private static Term naturalPass(Term term, List<RuleTrs> rules, List<WitnessAction> actions, int n) {
		term = apply(term, rules, actions.get(0), new Position());
		for (int i = 0; i <= n; i++)
			term = apply(term, rules, actions.get(1), below(new Position(0), 1, i));
		for (int i = 0; i <= n; i++)
			term = repeat(term, rules, actions.get(2), below(new Position(0), 1, i).addLast(0), n - i);
		for (int i = 0; i <= n; i++)
			term = apply(term, rules, actions.get(3), below(new Position(0), 1, i).addLast(0));
		term = apply(term, rules, actions.get(4), below(new Position(0), 1, n + 1));
		for (int i = n; i >= 0; i--)
			term = apply(term, rules, actions.get(5), below(new Position(0), 1, i));
		return apply(term, rules, actions.get(6), new Position());
	}

	/**
	 * Generates the full list before traversing it at the guard's fixed position.
	 *
	 * @param term the source state
	 * @param rules the original rules
	 * @param actions the six exported actions
	 * @param n the counter
	 * @return the next state
	 */
	private static Term generatedPass(Term term, List<RuleTrs> rules, List<WitnessAction> actions, int n) {
		term = apply(term, rules, actions.get(0), new Position());
		Position generator = new Position(0).addLast(0);
		for (int i = 0; i < n; i++)
			term = apply(term, rules, actions.get(1), below(generator, 1, i));
		term = apply(term, rules, actions.get(2), below(generator, 1, n));
		term = repeat(term, rules, actions.get(3), new Position(0), n);
		term = apply(term, rules, actions.get(4), new Position(0));
		return apply(term, rules, actions.get(5), new Position());
	}

	/**
	 * Evaluates guards on p and q-1, then doubles q under successive constructor pairs.
	 *
	 * @param term the source state
	 * @param rules the original rules
	 * @param actions the seven exported actions
	 * @param n the phase, with p=n and q=2^n
	 * @return the next state
	 */
	private static Term doublingPass(Term term, List<RuleTrs> rules, List<WitnessAction> actions, int n) {
		int q = 1 << n;
		term = apply(term, rules, actions.get(0), new Position());
		term = repeat(term, rules, actions.get(1), new Position(0), n);
		term = apply(term, rules, actions.get(2), new Position(0));
		term = repeat(term, rules, actions.get(3), new Position(1), q - 1);
		term = apply(term, rules, actions.get(4), new Position(1));
		for (int i = 0; i < q; i++)
			term = apply(term, rules, actions.get(5), below(new Position(3), 0, 2 * i));
		return apply(term, rules, actions.get(6), below(new Position(3), 0, 2 * q));
	}

	/**
	 * Repeats a rule at one fixed position, possibly zero times.
	 *
	 * @param term the source term
	 * @param rules the original rules
	 * @param action the exported action
	 * @param position the selected internal position
	 * @param count the repetition count
	 * @return the rewritten term
	 */
	private static Term repeat(Term term, List<RuleTrs> rules, WitnessAction action, Position position, int count) {
		for (int i = 0; i < count; i++) term = apply(term, rules, action, position);
		return term;
	}

	/**
	 * Rewrites independently at a position admitted by the exported action.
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
	 * Extends a position through repeated child indexes.
	 *
	 * @param position the initial position
	 * @param child the zero-based child index
	 * @param depth the number of appended indexes
	 * @return the extended position
	 */
	private static Position below(Position position, int child, int depth) {
		for (int i = 0; i < depth; i++) position = position.addLast(child);
		return position;
	}

	/**
	 * Builds an expected boundary state independently of recognition.
	 *
	 * @param kind the schema
	 * @param n the phase
	 * @return the ground state text
	 */
	private static String state(String kind, int n) {
		if (kind.equals("generated")) return "produce(" + numeral(n) + ")";
		if (!kind.equals("natural")) return "state(ok,ok," + numeral(n) + "," + numeral(1 << n) + ")";
		String list = "empty";
		for (int i = 0; i <= n; i++) list = "node(" + numeral(i) + "," + list + ")";
		return "produce(" + list + ")";
	}

	/**
	 * Renders a unary numeral.
	 *
	 * @param n the value
	 * @return the numeral text
	 */
	private static String numeral(int n) {
		return "next(".repeat(n) + "zero" + ")".repeat(n);
	}

	/**
	 * Parses a term in a fresh variable scope.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if parsing fails
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Builds rules with an unrelated first rule and shared or distinct predicates.
	 *
	 * @param kind the schema
	 * @return the original rules with fresh variable scopes
	 * @throws IOException if parsing fails
	 */
	private static List<RuleTrs> rules(String kind) throws IOException {
		List<String> text = new ArrayList<>(List.of("unused(X) -> X"));
		if (kind.equals("natural")) text.addAll(List.of(
				"produce(XS) -> branch(list(XS),XS)",
				"branch(ok,node(X,XS)) -> produce(node(next(X),node(X,XS)))",
				"list(node(X,XS)) -> both(nat(X),list(XS))", "list(empty) -> ok",
				"nat(next(X)) -> nat(X)", "nat(zero) -> ok", "both(ok,ok) -> ok"));
		else if (kind.equals("generated")) text.addAll(List.of(
				"produce(X) -> branch(list(generate(X)),next(X))", "branch(ok,X) -> produce(X)",
				"generate(next(X)) -> node(next(X),generate(X))", "generate(zero) -> empty",
				"list(node(X,XS)) -> list(XS)", "list(empty) -> ok"));
		else {
			String second = kind.equals("shared") ? "nat" : "other";
			text.add("state(ok,ok,X,next(Y)) -> state(nat(X)," + second + "(Y),next(X),twice(next(Y)))");
			text.addAll(List.of("nat(next(X)) -> nat(X)", "nat(zero) -> ok"));
			if (kind.equals("doubling")) text.addAll(List.of("other(next(X)) -> other(X)", "other(zero) -> ok"));
			text.addAll(List.of("twice(next(X)) -> next(next(twice(X)))", "twice(zero) -> zero"));
		}
		List<RuleTrs> rules = new ArrayList<>();
		for (String rule : text) rules.add(new ParserString().parseTrsRule(rule, new HashMap<>()));
		return rules;
	}
}
