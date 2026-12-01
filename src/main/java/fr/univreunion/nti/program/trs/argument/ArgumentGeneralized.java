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

package fr.univreunion.nti.program.trs.argument;

import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Optional;

import fr.univreunion.nti.program.Argument;
import fr.univreunion.nti.program.Program;
import fr.univreunion.nti.program.trs.RuleTrs;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.witness.DerivationWitness;
import fr.univreunion.nti.program.witness.OriginalTrsRules;
import fr.univreunion.nti.program.witness.WitnessAction;
import fr.univreunion.nti.term.Variable;

/**
 * A non-termination argument produced when searching for
 * a generalized rewrite rule. It embeds the rewrite
 * rule that provides this argument.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */

public class ArgumentGeneralized implements Argument {

	/**
	 * The rule that provides this argument.
	 */
	private final RuleTrs rule;

	/**
	 * Builds a non-termination argument
	 * provided by the specified generalized
	 * rewrite rule.
	 *
	 * @param rule the generalized rewrite rule that
	 * provides this argument
	 */
	public ArgumentGeneralized(RuleTrs rule) {
		this.rule = rule;
	}

	/**
	 * Exports the generalized-rule witness using an unrestricted position.
	 *
	 * @param originalProgram the original program underlying this proof
	 * @return the witness, or an empty optional if the original program is not a TRS
	 */
	@Override
	public Optional<DerivationWitness> getWitness(Program originalProgram) {
		if (!(originalProgram instanceof Trs trs))
			return Optional.empty();
		// An extra RHS variable may be instantiated with the starting term at
		// every step. Its occurrence supplies the next redex, including when
		// that occurrence is at the root.
		return Optional.of(DerivationWitness.rewritingLoop(
				this.rule.getLeft().toString(),
				List.of(new WitnessAction(
						OriginalTrsRules.numberOf(trs, this.rule),
						"any")), "root"));
	}


	/**
	 * Returns a detailed String representation of
	 * this argument (usually used while printing
	 * proofs in verbose mode).
	 * 
	 * @param indentation the number of single spaces
	 * to print at the beginning of each line of the
	 * detailed representation
	 * @return a detailed String representation of
	 * this argument
	 */
	@Override
	public String getDetails(int indentation) {
		return "";
	}
	
	/**
	 * Returns a String representation of the kind
	 * of witness provided by this argument.
	 * 
	 * @return a String representation of the kind
	 * of witness provided by this argument
	 */
	@Override
	public String getWitnessKind() {
		return "generalized rule";
	}
	
	/**
	 * Returns a string representation of this argument.
	 * 
	 * @return a string representation of this argument
	 */
	@Override
	public String toString() {
		Map<Variable,String> variables = new HashMap<>();
		String certificate = this.rule.getLeft().toString(variables, false);
		
		return
				// "* Certificate: " + certificate + " from a " + this.getWitnessKind() +
				// "\n* Description:\n" +
				"* Certificate: " + certificate + " is non-terminating\n" +
				"* Description:\n" + 
				"The following generalized rule was detected\n" +
				"in the analyzed TRS:\n" +
				this.rule.toString(variables, false) +
				"\nHence, the term " + certificate +
				"\nstarts an infinite rewrite sequence w.r.t.\nthe analyzed TRS.";
	}
}
