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

package fr.univreunion.nti;

import static org.junit.jupiter.api.Assertions.*;

import java.io.IOException;
import java.io.PrintWriter;
import java.io.StringWriter;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;

import org.junit.jupiter.api.Test;
import org.junit.jupiter.api.io.TempDir;

import fr.univreunion.nti.parse.ProgramFactory;
import fr.univreunion.nti.program.AnalysisContext;
import fr.univreunion.nti.program.Proof;
import fr.univreunion.nti.program.trs.Trs;
import fr.univreunion.nti.program.trs.prooftech.TechRootVariantCycle;

/** Regression tests for the identity of the input attached to exported witnesses. */
class WitnessInputIdentityTest {
    @TempDir Path directory;

    /** Checks both CLI export paths against independently calculated digests. */
    @Test
    void cliHashesExactLpAndTrsBytes() throws IOException {
        List<String> sources = List.of(
                "%query: p(i).\np(X) :- p(X).\n",
                "%query: p(i).\r\np(X) :- p(X).\r\n% café\r\n",
                "(VAR x)\n(RULES f(x) -> f(x))\n",
                "(VAR x)\r\n(RULES f(x) -> f(x))\r\n(COMMENT café)\r\n");
        List<String> digests = List.of("cd13703f4f69ab9d15365f313d0474a4100cc97c0b2406a891ad81e8ec2099d7",
                "7cf98156c07942a784d8733821c4c9d14fddd3e7a285b124c62dd7b77160ca82",
                "3086a2e7835b5cafb393f66f5a89e74ac1e0b3ee68a3d01db544af289bf4aaa4",
                "6d57c6ca1f7ba5d534c664e76e988b379c81bd890890a2314ceb8a580ed773bc");
        for (int i = 0; i < sources.size(); i++) {
            Path input = directory.resolve("input" + i + (i < 2 ? ".pl" : ".trs"));
            Files.writeString(input, sources.get(i));
            Path output = directory.resolve("witness" + i + ".json");
            new NtiRunner().analyze(Options.parse(new String[] {
                    input.toString(), "-witness-json=" + output }), printer());
            String json = Files.readString(output);
            assertTrue(json.contains("\"format_version\": 1,"), json);
            assertTrue(json.contains("\"input_sha256\": \"" + digests.get(i) + "\""), json);
        }
    }

    /** The digest survives replacement of the source after parsing. */
    @Test
    void exportRetainsParsedInputIdentity() throws IOException {
        Path input = directory.resolve("source.trs");
        Files.writeString(input, "(VAR x)\n(RULES f(x) -> f(x))\n");
        var parsed = ProgramFactory.parseWithInputSha256(input.toString());
        Files.writeString(input, "changed after parsing");
        Proof proof = new TechRootVariantCycle().run((Trs) parsed.program(), new AnalysisContext(false, null));
        Path output = directory.resolve("retained.json");
        WitnessExporter.export(proof, parsed.program(), parsed.inputSha256(), output, printer());
        assertTrue(Files.readString(output).contains("\"input_sha256\": \"" + "3086a2e7835b5cafb393f66f5a89e74ac1e0b3ee68a3d01db544af289bf4aaa4" + "\""));
    }

    private static Printer printer() {
        return new Printer(new PrintWriter(new StringWriter()), false, false);
    }
}
