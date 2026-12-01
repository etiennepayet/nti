# CONTEXT.md

## Distribution scope

This protocol is retained for context. The minimal release supports final proof checks, not every historical investigation. Restore the release data using the [artifact README](../README.md). The category reference PDF and most exploratory session material mentioned below are not distributed in this minimal package.

## Project

Termination and nontermination proofs for term rewriting systems (TRSs) used in [TermCOMP](https://termination-portal.org/wiki/Termination_Competition).

For each selected TRS, attempt to prove either termination or nontermination. A result is considered established only when the corresponding CPF certificate is successfully validated by [CeTA 3.9](https://isafor-ceta.uibk.ac.at) and the certified input and property have been checked against the original benchmark.

For each established result, provide a human-readable mathematical transcription of the validated certificate in LaTeX. For an established nontermination result, also provide a nontermination witness in the specified JSON format. Do not assume that every selected problem can be solved.

## References

Paths below are relative to this `TRS_Standard/` directory unless stated otherwise.

- Category definition: Chapter 2 of `../termcomp-reference.pdf`.
- Certificate reference: `ceta-reference.md`.
- Nontermination witness specification: `../nonterm-witness/nonterm-witness.tex` (with a PDF in the same directory).

Read the category definition before working on benchmarks, the certificate reference before generating certificates, and the witness specification before generating witnesses. Respect exactly the rewriting relation and termination property defined for the category; do not silently substitute a restricted strategy or a different property.

If `ceta-reference.md` is empty or incomplete, proceed using the available CeTA documentation and record any missing prerequisites. Add only verified certificate examples or proof tips to this shared reference, with their source, applicable conditions, and validation details. Distinguish conjectures and unsuccessful experiments from verified guidance; keep them in experiment reports.

## Benchmark Selection

The project root is this `TRS_Standard/` directory inside the `LLM-TermCOMP/` artifact. It contains:

- `TPDP-TRS_Standard/`: benchmark TRSs;
- `TermCOMP2026-TRS_Standard.html`: the local competition-results snapshot;
- `results/`: generated outputs.

Select exactly those TRSs whose VBS (Virtual Best Solver) entry is `MAYBE` in the supplied HTML file. This file is the selection snapshot; do not describe it as a continuously updated account of all known results. If an entry cannot be mapped unambiguously to a benchmark file, record the discrepancy instead of guessing or silently dropping it.

Before proof search, create `results/benchmark-inventory.md`, listing each selected benchmark by its path relative to `TPDP-TRS_Standard/`, its VBS entry, and any selection or mapping issues. Record the SHA-256 hash of the HTML snapshot. Maintain `results/summary.md` with one entry per selected benchmark: relative path, status, and link to its experiment report. Account explicitly for benchmarks not yet attempted.

## Output Structure

Preserve the benchmark directory hierarchy. For example, for `TPDP-TRS_Standard/family/xxx.ari`, use `results/family/xxx/`.

Always produce:

- `CONTEXT.md`: problem specification, including the original benchmark path and SHA-256 hash, the property being investigated, applicable references, and any problem-specific constraints;
- `xxx-experiment-report.md`: attempts, status, provenance, validation evidence, and lessons learned.

For an established termination or nontermination result, also produce:

- `xxx-certificate.cpf.xml`: the validated CPF certificate;
- `xxx-certificate.tex`: a standalone, human-readable mathematical transcription of that certificate;
- `xxx-certificate-validation.log`: the captured CeTA output, with the command, version, and exit code recorded here or in the experiment report.

For an established nontermination result, also produce:

- `xxx-nonterm-witness.json`: the nontermination witness.

Keep failed or unvalidated candidate certificates clearly identified as experimental, using different filenames or a separate subdirectory. Do not present them as final deliverables. Record any missing supporting artifact even when the underlying certified result is established.

## Correctness and Validation

### Certificate

Verify that the TRS and rewriting semantics represented by the certificate match the original benchmark. Document any renaming, encoding, or transformation and justify why the certified property applies to the original TRS. Never alter the benchmark to make certification succeed.

Run CeTA 3.9 on the final certificate. Preserve:

- the exact CeTA version and executable location;
- the command and working directory used;
- standard output, standard error, and exit code;
- SHA-256 hashes of the original benchmark and the certificate actually checked.

Check CeTA's explicit validation result as well as the exit code. Never report a certificate as validated unless CeTA 3.9 has actually accepted that exact file. Revalidate after any certificate modification. If CeTA cannot be run, report the candidate as unvalidated and explain the blocker.

Existing certificates may be reused, including certificates found in an official CeTA distribution. Record their exact source, version or revision, original location, and any modifications. Check their correspondence to the benchmark and validate them locally with CeTA 3.9; do not rely solely on an earlier validation claim.

### Mathematical Transcription

The LaTeX document must faithfully explain the validated certificate, including intermediate transformations, their applicability conditions, and the mathematical data needed to check the argument. It must not replace the certified argument with a different, unchecked proof. Make the correspondence between the written proof and the certificate explicit.

Compile the final standalone LaTeX document and record the command and outcome. If compilation cannot be performed, report that limitation. A compilation failure does not invalidate an accepted CPF certificate, but leaves the transcription deliverable incomplete.

### Nontermination Witness

Check that the JSON witness conforms to the referenced specification and describes a valid infinite reduction for the original TRS. Explain its relationship to the validated nontermination certificate and document how its mathematical validity was checked. Use a witness validator if available; otherwise describe the checks performed and their limitations. JSON syntax validation alone is insufficient.

### Position-set witness convention (24 October 2026)

Use the five fields `rewriting strategy` (`"no strategy"` here), `start`, `stem`, `loop`, and `loop prefix`. Each step is `"(rN,p)"` with original one-based rule numbering. A precise p (`root` or a dot-separated one-based position) represents its singleton; `any` represents all positions. No other set syntax is supported. During complete pass k, every allowed set L is uniformly prefixed to q^k L, including `any`: choices must be inside the subterm at q^k. Keep this prefix fixed throughout all steps, repetitions and blocks of a pass. The stem is unprefixed; the prefix field itself must be precise, never `any`. In logic programming the prefix is empty and positions are atom indices; local replay tools only implement unrestricted TRSs.

All **16/16** original nontermination witnesses are now complete: eight retain precise positions (including synchronized ex7_4/ex7_9), eight use `any` and empty prefix. The auxiliary witness remains scoped to the extracted base system. See [current registry](results/session-2026-10-24-witness-positions/current-witness-registry.json), [extension report](results/session-2026-10-24-position-sets/session-report.md) and [checking workflow](tools/README.md).

Validity is existential, not universal over all position choices. For `any`, save concrete choices separately for finite replay; check set membership and actual rule applicability, never substitute greedy search for the mathematical argument. Universal validity still requires the documented induction or loop proof. Earlier fixed-position migration failures are historical, not missing deliverables under this extension. Legacy JSONs and old session scripts are historical evidence, not current publishers or validators.

## Status and Unsuccessful Attempts

Use one of the following result statuses:

- `proved-terminating`: CeTA 3.9 accepted a termination certificate and its correspondence to the original benchmark was checked;
- `proved-nonterminating`: CeTA 3.9 accepted a nontermination certificate and its correspondence to the original benchmark was checked;
- `unresolved`: no validated result was obtained within the recorded effort;
- `blocked`: a missing prerequisite or external issue prevents the required work or validation; state the blocker and what would resolve it.

Use `not-attempted` in the inventory and summary for benchmarks not yet investigated. Track completion of the LaTeX, witness, and other deliverables separately from the mathematical result status. Report contradictory accepted results as an inconsistency requiring investigation, never as an ordinary success.

An unsuccessful search, a timeout, or rejection of a candidate certificate establishes neither termination nor nontermination. Record useful partial results and rejected approaches without presenting them as proofs.

## Work Strategy and Resumption

Begin with a bounded first pass over the selected benchmarks, then deepen the most promising cases. Before searching, record the working limits for this run: time per benchmark, overall effort, and any limits on external tools. Follow user-supplied limits; if none are given, choose and document reasonable finite limits without requiring clarification. Record the actual effort and reasons for stopping. Reaching a limit means `unresolved`, unless a separate blocker applies.

Inspect existing results before starting. Reuse verified work, preserve existing validated certificates and reports, and avoid overwriting a successful result with an unvalidated candidate. When resuming, check file hashes and validation evidence and record what was reused or rechecked. Keep benchmark files and supplied reference specifications unchanged, except for the explicitly permitted verified additions to `ceta-reference.md`.

### Rotation after unsuccessful focused work

After two focused sessions on a TRS without decisive progress toward an original-input CeTA certificate, put it on hold and move to an eligible benchmark not yet investigated, or otherwise one with the least focused exploration. Repeating parameter changes within the same failed approach does not count as a new idea. Record the sessions, partial results, unsuccessful approaches, stopping reason and an explicit restart point. A scheduling hold leaves the mathematical status `unresolved`; it is not an external blocker.

Resume an automatically held benchmark only with a concrete new approach that addresses a documented obstacle. An explicit user hold takes precedence and requires the user's instruction to resume. Preserve all validated results and their scopes. Respect session time and quota limits, including time for validation and reporting.

As explicitly requested on 20 October 2026, `Various_04/04.ari`, `Various_04/05.ari` and `Various_04/08.ari` are on hold. `Secret_06_TRS/tpa07.ari` remains on hold. Previously recorded user holds remain in force. Consult the inventory, summary and individual reports for evidence and restart points.

## Experiment Report

Each `xxx-experiment-report.md` must include:

- **Problem and status**: benchmark path and hash, investigated property, result status, and deliverable completion.
- **Methods and effort**: strategies tried, tools and versions, working limits, actual effort, and stopping reason.
- **Result and provenance**: the established result or remaining uncertainty; sources and modifications of reused certificates or arguments.
- **Tool contributions**: the actual role of NTI and every other tool used, as specified below, with links to the supporting outputs or provenance records.
- **Validation**: input correspondence checks, CeTA command and outcome, file hashes, log locations, LaTeX compilation outcome, and witness checks where applicable.
- **Difficulties and lessons learned**: rejected candidates, pitfalls, successful strategies, and verified guidance added to the shared reference.
- **Next steps**: concrete remaining work for unresolved or blocked problems and incomplete deliverables.

## Tool Contributions and Attribution

Systematically record tool contributions in each benchmark's experiment report and maintain the corresponding overview in `results/benchmark-inventory.md`. Update this attribution whenever a result is established, extended or revised, and keep the overview linked from `results/summary.md`.

For NTI and every other tool used (for example AProVE, Z3 or MiniSat), distinguish:

- discovery of a concrete loop, infinite family, termination argument or other mathematical lead;
- an indirect contribution through an earlier argument, certificate template or construction script, identifying that source;
- production of a CPF certificate, reuse of an existing certificate, or local manual/scripted construction from a proposed argument;
- independent certification, input-correspondence checks, witness replay and document compilation, separately from proof discovery;
- unsuccessful or inconclusive searches, timeouts, rejected arguments and missing dependencies, without attributing an established result to those attempts.

For every tool mentioned in a session report, explicitly distinguish the activities performed during that session (several may apply):

- **Tool execution:** state whether the tool was actually run, for which input and purpose (proof search, certification, replay, etc.), and link to the command, version, limits and captured outcome. Execution of an inspection utility does not count as execution of the inspected solver.
- **Code inspection:** identify the source files and revision, or the binary/classes and version or hash inspected; state whether source code was read or compiled code was disassembled (for example with javap), what was learned, and link to the evidence. Do not describe bytecode inspection as reading source code.
- **Documentation consultation:** identify the documentation, papers or examples consulted, their version or revision where available, and the information used, with references.

Do not use ambiguous descriptions such as "consulted AProVE" or "used NTI" without specifying these activities. Explicitly say when no solver execution or proof search was performed. Record reuse of earlier outputs, certificates or construction scripts separately, identifying the originating session and producer; reuse does not imply that the producer was executed again. Apply these distinctions in the benchmark reports and in the inventory's tool-contribution overview.

Identify which parts were constructed manually. If a tool supplied only a lead, explain the additional work needed to obtain the accepted proof. For reused certificates, distinguish the original producer's attribution from tools successfully run in the current session; record unknown producer versions as unknown. Do not infer tool involvement from a benchmark's family name. Merely invoking a tool is not evidence that it contributed to the successful argument.

For every established result, the inventory overview must identify the roles of NTI, any other contributing tools, the source of the argument and CPF, and CeTA 3.9 as certifier, with links to the detailed report and evidence. Explicitly state when NTI had no decisive role or only an indirect role. For unresolved inputs, retain attempted-tool roles and outcomes in the reports and summarize them in the overview without claiming a successful proof. Keep auxiliary results and synthetic tool checks separate from results for the full original selected benchmarks.

## Language

- Human-readable mathematical proofs: English.
- Experiment reports and documentation: English.
- Conversation with the user: French.

