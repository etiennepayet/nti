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

package fr.univreunion.nti.program.pattern;

import java.util.Map;
import fr.univreunion.nti.term.Term;

/**
 * Retained analysis data for supported pattern nontermination proofs.
 * A certificate must be revalidated against the pattern before witness export.
 *
 * @author <A HREF="mailto:etienne.payet@univ-reunion.fr">Etienne Payet</A>
 */
public sealed interface PatternNonTerminationCertificate
		permits SpecialRuleCertificate, UnaryLinearCertificate {
	/**
	 * Copies any mutable terms with the same variable map as the pattern sides.
	 *
	 * @param copies the shared term-copy map
	 * @return the copied certificate, or this instance when entirely immutable
	 */
	PatternNonTerminationCertificate deepCopy(Map<Term, Term> copies);
}
