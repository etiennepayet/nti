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
import java.util.HashSet;
import java.util.List;
import java.util.Set;

import org.junit.jupiter.api.Test;

import fr.univreunion.nti.parse.string.ParserString;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.Verbosity;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechUnaryShuttleGrowth;
import fr.univreunion.nti.term.Position;
import fr.univreunion.nti.term.Substitution;
import fr.univreunion.nti.term.Term;

/**
 * Replays modular shuttle witnesses using independently specified residue
 * tables and explicit marker positions. Finite replay tests the exporter;
 * the schema's divisibility and growth conditions justify infinite validity.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
class BlockShuttleWitnessTest {
	/**
	 * Checks expanding right blocks and initially empty right and left traversals.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void expandingBlocksChangeResidueAndAllowZeroTraversals() throws IOException {
		checkModes(new Schema(1, 2, 3, 1,
				List.of(new Switch(0, 0, 0), new Switch(1, 0, 1)), List.of(1, 0)), 8);
	}

	/**
	 * The third switch is first used on pass 2, after the two sampled phases.
	 * This prevents export from being reconstructed from the printed prefix.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void includesSwitchesAbsentFromTheSampledPrefix() throws IOException {
		checkModes(new Schema(1, 3, 3, 1,
				List.of(new Switch(0, 0, 1), new Switch(1, 0, 2), new Switch(2, 0, 3)),
				List.of(1, 2, 0)), 8);
	}

	/**
	 * Alternates between switches sharing the same LHS, selected according to
	 * divisibility by the left stride. An ineligible no-growth switch is omitted.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void leftStrideControlsSwitchSelection() throws IOException {
		checkModes(new Schema(2, 1, 1, 0,
				List.of(new Switch(0, 0, 1), new Switch(0, 1, 0), new Switch(0, 0, 0)),
				List.of(0, 1)), 8);
	}

	/**
	 * Deduplicates a switch used by every residue class, including the largest
	 * supported left stride. The exported loop has four singleton blocks.
	 *
	 * @throws IOException if a rule or term cannot be parsed
	 */
	@Test
	void sharesOneSwitchBlockAcrossResidues() throws IOException {
		checkModes(new Schema(3, 1, 3, 0, List.of(new Switch(0, 0, 1)), List.of(0, 0, 0)), 4);
		checkModes(new Schema(8, 1, 8, 0, List.of(new Switch(0, 0, 1)),
				Collections.nCopies(8, 0)), 3);
	}

	/**
	 * Checks that a missing residue or a shrinking right transport still leaves
	 * the detector inconclusive; exporting does not broaden recognition.
	 *
	 * @throws IOException if a rule cannot be parsed
	 */
	@Test
	void incompleteAndShrinkingSchemasRemainInconclusive() throws IOException {
		for (Schema schema : List.of(
				new Schema(1, 2, 3, 1, List.of(new Switch(1, 0, 1)), List.of(0)),
				new Schema(1, 2, 1, 1, List.of(new Switch(0, 0, 0), new Switch(1, 0, 1)), List.of(1, 0)))) {
			Trs trs = new Trs("invalid block", rules(schema.texts()), "FULL");
			Proof proof = new TechUnaryShuttleGrowth().run(trs, new AnalysisContext(false, null));
			assertEquals(Proof.ProofResult.MAYBE, proof.getResult());
		}
	}

	/**
	 * Checks numbering when the original rule objects are reordered, and refuses
	 * unrelated rule identities rather than exporting stale cached numbers.
	 *
	 * @throws IOException if a rule cannot be parsed
	 */
	@Test
	void exportUsesOriginalRuleIdentities() throws IOException {
		Schema schema = new Schema(1, 2, 3, 1,
				List.of(new Switch(0, 0, 0), new Switch(1, 0, 1)), List.of(1, 0));
		List<RuleTrs> canonical = rules(schema.texts());
		Trs trs = new Trs("original", canonical, "FULL");
		Argument argument = new TechUnaryShuttleGrowth().run(trs,
				new AnalysisContext(false, null)).getArgument();
		assertNotNull(argument);
		assertTrue(argument.getWitness(null).isEmpty());
		List<RuleTrs> reordered = new ArrayList<>(canonical);
		Collections.reverse(reordered);
		DerivationWitness witness = argument.getWitness(new Trs("reordered", reordered, "FULL")).orElseThrow();
		checkBlocks(witness, schema, canonical, reordered);
		replay(witness, schema, reordered, 6);
		Trs foreign = new Trs("foreign", rules(schema.texts()), "FULL");
		assertThrows(IllegalArgumentException.class, () -> argument.getWitness(foreign));
	}

	/**
	 * Tests both input orders and identical JSON across verbosity levels.
	 *
	 * @param schema the independently specified test schema
	 * @param passes the number of complete passes to replay
	 * @throws IOException if a rule or term cannot be parsed
	 */
	private static void checkModes(Schema schema, int passes) throws IOException {
		for (boolean reverse : List.of(false, true)) {
			String expectedJson = null;
			for (Verbosity verbosity : Verbosity.values()) {
				List<RuleTrs> canonical = rules(schema.texts());
				List<RuleTrs> ordered = new ArrayList<>(canonical);
				if (reverse) Collections.reverse(ordered);
				Trs trs = new Trs("block shuttle", ordered, "FULL");
				String before = ordered.toString();
				Proof proof = new TechUnaryShuttleGrowth().run(trs, new AnalysisContext(verbosity, null, true));
				assertEquals(Proof.ProofResult.NO, proof.getResult());
				Argument argument = proof.getArgument();
				String certificate = argument.toString();
				assertTrue(certificate.contains("Selected residue table:"));
				DerivationWitness witness = argument.getWitness(trs).orElseThrow();
				assertEquals(witness, argument.getWitness(trs).orElseThrow());
				assertEquals(certificate, argument.toString());
				assertEquals(before, ordered.toString());
				checkBlocks(witness, schema, canonical, ordered);
				assertEquals(new HashSet<>(schema.selected()), replay(witness, schema, ordered, passes));
				String json = WitnessJson.serialize(witness, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
				if (expectedJson != null) assertEquals(expectedJson, json);
				expectedJson = json;
			}
		}
	}

	/**
	 * Checks singleton block order, deduplication, positions and input numbering.
	 *
	 * @param witness the exported witness
	 * @param schema the independently specified schema
	 * @param canonical the rule objects in test schema order
	 * @param ordered the actual input order
	 */
	private static void checkBlocks(DerivationWitness witness, Schema schema,
			List<RuleTrs> canonical, List<RuleTrs> ordered) {
		assertEquals(DerivationWitness.Strategy.REWRITING, witness.strategy());
		assertEquals("root", witness.loopPrefix());
		assertTrue(witness.stem().isEmpty());
		List<Integer> expectedIndices = new ArrayList<>(List.of(3, 2));
		expectedIndices.addAll(schema.selected().stream().distinct().map(i -> 4 + i).toList());
		expectedIndices.add(1);
		List<List<WitnessAction>> expected = new ArrayList<>();
		for (int i = 0; i < expectedIndices.size(); i++) {
			int number = ordered.indexOf(canonical.get(expectedIndices.get(i))) + 1;
			expected.add(List.of(new WitnessAction(number, i == 0 ? "root" : "any")));
		}
		assertEquals(expected, witness.loop());
	}

	/**
	 * Replays the activation, right traversal, selected optional switch and left
	 * traversal, checking the expected counter and shared tail at each boundary.
	 *
	 * @param witness the exported witness
	 * @param schema the test's expected parameters and residue table
	 * @param rules the original input rules
	 * @param passes the number of complete passes
	 * @return the indices of the switches actually exercised
	 * @throws IOException if a term cannot be parsed
	 */
	private static Set<Integer> replay(DerivationWitness witness, Schema schema,
			List<RuleTrs> rules, int passes) throws IOException {
		Term current = parse(witness.start());
		assertTrue(current.isVariantOf(parse(state(0))));
		Set<Integer> visited = new HashSet<>();
		List<Integer> switches = schema.selected().stream().distinct().toList();
		int n = 0;
		for (int pass = 0; pass < passes; pass++) {
			int selected = schema.selected().get(n % schema.selected().size());
			Switch markerSwitch = schema.switches().get(selected);
			visited.add(selected);
			int q = (n + schema.growth()) / schema.input();
			int leading = q * schema.output() + markerSwitch.before();
			assertEquals(0, leading % schema.left());
			current = apply(current, rules, witness.loop().get(0), 0);
			for (int i = 0; i < q; i++)
				current = apply(current, rules, witness.loop().get(1), 1 + i * schema.output());
			// Every other optional switch block has repetition count zero.
			current = apply(current, rules, witness.loop().get(2 + switches.indexOf(selected)),
					1 + q * schema.output());
			for (int i = 1; i <= leading / schema.left(); i++)
				current = apply(current, rules, witness.loop().getLast(), 1 + leading - i * schema.left());
			int next = leading + markerSwitch.after();
			assertTrue(next > n);
			n = next;
			assertTrue(current.isVariantOf(parse(state(n))), "pass " + pass + ": " + current);
		}
		return visited;
	}

	/**
	 * Applies one exported singleton block at an explicit position on the spine.
	 *
	 * @param source the source term
	 * @param rules the original input rules
	 * @param block the exported singleton block
	 * @param depth the chosen unary depth, zero for the root
	 * @return the rewritten term
	 */
	private static Term apply(Term source, List<RuleTrs> rules, List<WitnessAction> block, int depth) {
		assertEquals(1, block.size());
		WitnessAction action = block.getFirst();
		Position position = new Position();
		for (int i = 0; i < depth; i++) position = position.addLast(0);
		assertTrue(action.position().equals("any") ||
				action.position().equals(WitnessAction.formatPosition(position)));
		RuleTrs rule = rules.get(action.ruleNumber() - 1).deepCopy();
		Substitution substitution = new Substitution();
		assertTrue(rule.getLeft().isMoreGeneralThan(source.get(position), substitution));
		return source.replace(position, rule.getRight().apply(substitution));
	}

	/**
	 * Renders a phase boundary independently of the producing proof.
	 *
	 * @param exponent the unary counter
	 * @return the expected term text
	 */
	private static String state(int exponent) {
		return "wall(left(" + tower("wall(X)", exponent) + "))";
	}

	/**
	 * Renders a unary power of the renamed counter symbol.
	 *
	 * @param tail the term below the counter
	 * @param exponent the counter value
	 * @return the unary term text
	 */
	private static String tower(String tail, int exponent) {
		return "step(".repeat(exponent) + tail + ")".repeat(exponent);
	}

	/**
	 * Parses a term with fresh variables.
	 *
	 * @param text the term text
	 * @return the parsed term
	 * @throws IOException if the term cannot be parsed
	 */
	private static Term parse(String text) throws IOException {
		return new ParserString().parseTerm(text, new HashMap<>());
	}

	/**
	 * Parses rules with separate variable scopes.
	 *
	 * @param texts the input rules
	 * @return the parsed rules
	 * @throws IOException if a rule cannot be parsed
	 */
	private static List<RuleTrs> rules(List<String> texts) throws IOException {
		List<RuleTrs> result = new ArrayList<>();
		for (String text : texts) result.add(new ParserString().parseTrsRule(text, new HashMap<>()));
		return result;
	}

	/**
	 * One independently specified switch R(a^e(b(x))) -> a^c(L(a^d(b(x)))).
	 *
	 * @param residue the number of counters consumed
	 * @param before the number of counters before the resulting left marker
	 * @param after the number of counters after that marker
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Switch(int residue, int before, int after) {
		/**
		 * Renders this switch as an input rule.
		 *
		 * @return the rule text
		 */
		String text() {
			return "right(" + tower("wall(X)", this.residue) + ") -> " +
					tower("left(" + tower("wall(X)", this.after) + ")", this.before);
		}
	}

	/**
	 * An independent test fixture; selected switch indices are in residue order.
	 *
	 * @param left the left stride
	 * @param input the right input stride
	 * @param output the right output stride
	 * @param growth the activation growth
	 * @param switches the candidate switches in input order
	 * @param selected the expected selected index for each input residue
	 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
	 */
	private record Schema(int left, int input, int output, int growth,
			List<Switch> switches, List<Integer> selected) {
		/**
		 * Builds the test rules with an unused first rule to check numbering.
		 *
		 * @return the rules in canonical input order
		 */
		List<String> texts() {
			List<String> texts = new ArrayList<>(List.of("unused(c) -> c",
					tower("left(X)", this.left) + " -> left(" + tower("X", this.left) + ")",
					"right(" + tower("X", this.input) + ") -> " + tower("right(X)", this.output),
					"wall(left(X)) -> wall(right(" + tower("X", this.growth) + "))"));
			texts.addAll(this.switches.stream().map(Switch::text).toList());
			return texts;
		}
	}
}
