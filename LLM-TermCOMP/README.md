# LLM-Driven Termination and Nontermination Proof Construction for Term Rewrite Systems

This directory contains the experimental artifacts accompanying **“LLM-Driven Termination and Nontermination Proof Construction for Term Rewrite Systems”** by Étienne Payet, Fred Mesnard, and Fausto Spoto. It is located at `LLM-TermCOMP/` in the [`nti` repository](https://github.com/etiennepayet/nti), which also contains the source code of NTI.

The study investigates LLM-driven proof search and certificate construction for first-order term rewrite systems (TRSs), using OpenAI's **ChatGPT with the GPT-6 Astra model**. The authors drafted project-wide instructions and asked the assistant to complete them. The assistant drove the investigations, used NTI and AProVE on its own initiative, and proposed most follow-up prompts. The authors reviewed and submitted these prompts and intervened to pause stalled investigations. They instructed the assistant to validate certificates with CeTA and write LaTeX transcriptions; they did not propose proof arguments. The selected cohort consists of the 86 inputs whose virtual best solver answer is `MAYBE` in the saved TermCOMP 2026 `TRS_Standard` snapshot.

Both termination and nontermination proofs use **established criteria**. Termination proofs use dependency-pair techniques and size-change termination. Nontermination proofs use loops of the form `t ->+ C[t theta]` (three certificates), pattern-based parametric reductions (the five certified `EEG_IJCAR_12` inputs), and nonempty regular languages closed under rewriting and containing no normal forms for a selected subsystem (the eight certified `Transformed_CSR_04/LISTUTILITIES_*` variants). The article's Related Work section gives the corresponding references.

The two contributions are a documented case study with 29 certified results and records of the 57 unresolved cases, and a JSON format for nontermination witnesses with explicit semantics. The JSON witness format describes infinite rewrite schedules; it does not introduce a new nontermination criterion. These results do not establish that NTI or AProVE could discover every supplied proof merely by increasing their time budget.

Tables 3–5 list the 29 certified results: 11 based on analyzer proofs or arguments, 17 constructed without directly reusing such proofs or arguments, and 1 obtained by reusing an existing certificate unchanged. Thus, 28 certificates were constructed or adapted. These groups describe how certificates were obtained, not exclusive authorship of ideas. The [provenance reconstruction](paper-festschrift_giesl/evidence/targeted-review-provenance.json) records the source hashes and preserves the saved records of the Beerendonk certificate-repair episode; it is not a reconstructed chat transcript.

At the article's reporting cutoff, **23 October 2026**, the outcomes were:

| Outcome | Systems |
| --- | ---: |
| Certified terminating | 13 |
| Certified nonterminating | 16 |
| Unresolved | 57 |
| Total | 86 |

These are cumulative outcomes of an interactive investigation, not a controlled measurement of an autonomous model's performance. An established result requires both [CeTA](https://isafor-ceta.uibk.ac.at/) acceptance of its certificate in the **Certification Problem Format (CPF)**, an XML format for problems and proof data, and correspondence with the complete original input and intended property. The [official input-format documentation](https://isafor-ceta.uibk.ac.at/input.php) provides access to the CPF schema and examples. Auxiliary proofs and incomplete candidates are not counted as solved original benchmarks.

For each of the **29 reported successes**, validation covered:

- correspondence of the certified problem with the **complete original TRS and intended property**, including rules, symbol arities, variable conventions, and rewriting strategy;
- manual review by the authors and compilation of the mathematical transcription in LaTeX;
- correspondence of that transcription with the **CPF proof accepted by CeTA**, including intermediate transformations and their applicability conditions.

These checks have different scopes: CeTA verifies the CPF certificate, not the LaTeX text. The transcription was reviewed against the certified argument; successful compilation alone does not establish mathematical validity. Some LaTeX documents also contain supplementary arguments justifying why the JSON witnesses describe infinite reductions. These arguments are distinct from the CPF transcriptions and are not checked by CeTA; neither they nor finite witness replay enter the criterion for counting a benchmark as certified.

Start with the [article](paper-festschrift_giesl/main.pdf) and the [frozen cohort](paper-festschrift_giesl/evidence/cohort.json). The data for the checks are distributed separately as a release asset. Later reviews and witness-format updates are dated separately from the reporting cutoff.

The [section 6 classification](paper-festschrift_giesl/evidence/section-8-unresolved-review.tsv) lists all 57 unresolved benchmarks. Classes A–D describe recorded progress, not failure causes, and follow the order in the article. The historical filename retains `section-8`. Paths in the table are relative to `TRS_Standard/`. The reproduction data include every report and supporting trace cited in the table, together with the 17 auxiliary CPF files used for class B.

## Download the reproduction data first

The reproduction data are distributed as an asset of release **`llm-termcomp-artifact-v1`** of [etiennepayet/nti](https://github.com/etiennepayet/nti/releases/tag/llm-termcomp-artifact-v1).

From `LLM-TermCOMP/`, run:

```sh
python3 fetch_reproduction.py
```

The script downloads `LLM-TermCOMP-reproduction.tar.gz` from the tagged release, verifies its SHA-256 and all file hashes against [reproduction-manifest.json](reproduction-manifest.json), and restores the data under this directory. It does not use the repository's moving `latest` release. It checks existing files and refuses to replace differing content.

The same installation can be tested offline, or used with an archive downloaded manually:

```sh
python3 fetch_reproduction.py --archive /path/to/LLM-TermCOMP-reproduction.tar.gz
```

Archive SHA-256:

```text
5e9a6415a636653589e125c7ca1e24e57e15cbf6f6e7468aac08b6fdcbb9606d
```

The archive contains 468 files (about 165 MiB uncompressed; about 3.21 MiB compressed). Extracted data are ignored by the supplied `.gitignore` so that running the checks does not add the large data tree to Git. Do not commit the archive itself. The article can be compiled before installing the data; the proof and witness checks require installation.


### HTTPS certificate errors

If `python3 fetch_reproduction.py` reports `CERTIFICATE_VERIFY_FAILED`, Python could not verify the HTTPS certificate. This is a local certificate configuration problem, not evidence that the release is unpublished. Do not disable certificate verification.

On macOS, if `/etc/ssl/cert.pem` exists, use the system CA bundle for this command:

```sh
SSL_CERT_FILE=/etc/ssl/cert.pem python3 fetch_reproduction.py
```

For a lasting fix, configure the trusted CA certificates for your Python installation. Installations from python.org on macOS provide `Install Certificates.command` in their `/Applications/Python 3.x/` folder. On other systems, use the certificate setup recommended by your Python distributor; on a managed network, consult your administrator about its trusted CA certificates.

Alternatively, download `LLM-TermCOMP-reproduction.tar.gz` from the [release](https://github.com/etiennepayet/nti/releases/tag/llm-termcomp-artifact-v1) using your browser, then run:

```sh
python3 fetch_reproduction.py --archive /path/to/LLM-TermCOMP-reproduction.tar.gz
```

Offline installation performs the same archive and individual file hash checks.

## Organization

| Location | Distribution and contents |
| --- | --- |
| `paper-festschrift_giesl/` | **Git:** article source/PDF, LNCS style, review scripts, and audit and provenance records. |
| `nonterm-witness/` | **Git:** [witness specification source](nonterm-witness/nonterm-witness.tex) and [PDF](nonterm-witness/nonterm-witness.pdf). |
| `TRS_Standard/tools/` | **Git:** witness reader, replay checker, and tests; see its [README](TRS_Standard/tools/README.md). |
| `TRS_Standard/CONTEXT.md`, `ceta-reference.md` | **Git:** investigation protocol and verified certificate notes. Historical references may point outside this minimal distribution. |
| `TRS_Standard/TPDP-TRS_Standard/` | **Release:** the 86 cohort inputs in ARI format. |
| `TRS_Standard/TermCOMP2026-TRS_Standard.html` | **Release:** saved competition snapshot. |
| `TRS_Standard/results/` | **Release:** summary, inventory, selected benchmark reports, final certificates and validation logs, proof transcriptions, witnesses, replay dependencies, and negative controls. |
| `reproduction-manifest.json`, `fetch_reproduction.py` | **Git:** exact release file inventory, hashes, and installer. |

For `family/name.ari`, the data are restored under `TRS_Standard/results/family/name/`. Final certificates use `name-certificate.cpf.xml`; validation records use `name-certificate-validation.log`. The archive includes the LaTeX transcriptions of all 29 established proofs. Each `name-certificate.tex` is a **standalone document**, with its own preamble and document environment, and can be compiled directly with a suitable LaTeX installation, independently of the article. Individual transcription PDFs and exploratory subdirectories are not generally included.

The retained summary and reports are historical records and are not rewritten to remove references to omitted material. Some of their links therefore lead to sessions outside this release. The minimal package reproduces the supplied final checks; it does not distribute every failed attempt or reconstruct all discovery sessions. Intermediate article revisions, background PDFs, and the invitation email are omitted.

### Examples discussed in the article

After installing the archive, consult:

- `TRS_Standard/results/AProVE_06/div_notTermin/`: two reductions of the same term to different numerals yield a 69-step context loop.
- `TRS_Standard/results/AProVE_09_Inductive/gcdhard/`: a checked strategy switch, dependency pairs, local rule removal, and an induction excluding opposite successful comparisons.
- `TRS_Standard/results/EEG_IJCAR_12/emmes-nonloop-ex7_4/`: a nontermination family with increasing list lengths and helper computations.

## Reproducing the checks

All commands below assume a POSIX shell and that the current directory is **`LLM-TermCOMP/`**, unless a subshell explicitly changes it. Install the matching release archive as described above before running the proof checks.

### Prerequisites

- **Python 3.9 or later** with its standard library (the installer uses `Path.is_relative_to`). The checks below were rerun with Python 3.14.2; no third-party Python packages are required. Do not use `python3 -O`: the scripts use assertions to enforce checks.
- **CeTA 3.9** for certificate validation. Obtain a binary for your platform or the source distribution from the [official CeTA website](https://isafor-ceta.uibk.ac.at/). The verification commands do not require rerunning NTI or AProVE.
- For article compilation: `make`, `latexmk`, and a LaTeX installation providing pdfLaTeX, BibTeX, and the packages used by `main.tex`, including `xurl`. The LNCS class and bibliography style are supplied under `paper-festschrift_giesl/llncs/`.

Set the checker path to your actual installation:

```sh
CETA_BIN="/absolute/path/to/ceta"
"$CETA_BIN" --version
```

The expected version is `3.9`. Do not enable `--allow-assumptions`. A successful validation requires both exit code zero and the explicit output `CERTIFIED`.

**Generated audit files:** the article's Python scripts write JSON files under `paper-festschrift_giesl/evidence/`; the full audit also regenerates `cohort.json` from the current summary. Run them in a disposable checkout or preserve the supplied evidence before rerunning, for example:

```sh
REPLAY_BACKUP=$(mktemp -d)
cp -R paper-festschrift_giesl/evidence "$REPLAY_BACKUP/"
printf 'Original audit records saved in %s\n' "$REPLAY_BACKUP"
```

These scripts do not modify original benchmark inputs or final CPF certificates. New audit timestamps and absolute paths can differ from the recorded outputs.

### 1. Replay the examples printed in the article

```sh
python3 paper-festschrift_giesl/check_example.py --project TRS_Standard
python3 paper-festschrift_giesl/check_witness_examples.py
```

`check_example.py` reads the detailed rule-and-position table from the CPF transcription linked below and checks the reductions presented in Section 4.1.

Expected results:

- the division schedules in [the CPF transcription](TRS_Standard/results/AProVE_06/div_notTermin/div_notTermin-certificate.tex) replay against the original ARI rules, with helper lengths **26** and **18**, and a complete **69-step** reduction `T -> s(T)`;
- the two pedagogical JSON examples (§§5.2 and 5.4) replay for **12 phases each**;
- the third complete JSON object, printed in §5.5, matches the saved NTI export;
- the `any` variant printed in §5.2 replays for **12 phases (36 steps)**; a position outside the accumulated prefix is rejected, as is an infeasible second repetition at a fixed prefix;
- both scripts report `all_checks_passed: true`.

Outputs: `evidence/example-audit.json` and `evidence/witness-format-checks.json`, relative to the article directory. These are finite diagnostic checks. The context-closure and induction arguments in the article establish the universal claims.

To replay the NTI export printed in §5.5 against the original input, run:

```sh
python3 paper-festschrift_giesl/evidence/replay_nti_ex7_4.py
```

This checks **100 phases**, numbered 0–99, **16,250 rewrite steps**, and all 100 phase endpoints. The NTI export starts with the empty list; the witness constructed by the assistant starts with a singleton list. Finite replay does not establish infinite continuation.

### 2. Check the current project witnesses

```sh
(
  cd TRS_Standard
  python3 -B tools/check_nonterm_witnesses.py
  python3 -B -m unittest discover -s tools -p 'test_nonterm_witness.py'
)
```

The LLM assistant constructed the 16 witnesses and, on its own initiative and without human coding, developed the Python replay tool. Its functions are in `TRS_Standard/tools/nonterm_witness.py`; `check_nonterm_witnesses.py` uses them to check the study's witnesses. For actions using `any`, concrete positions supplied by the assistant are recorded in `witness-position-choices.json` in the corresponding benchmark directory.

The current [witness registry](TRS_Standard/results/witness-format-v1/current-witness-registry.json) identifies **16 original witnesses** migrated to format version 1. The reader checks the version and SHA-256 of the exact input bytes before replay. Field names use `snake_case`, including `rewriting_strategy` and `loop_prefix`; unrestricted rewriting is denoted by `"no_strategy"`. Earlier development spellings are rejected. Historical traces retain their original spelling. The schedules comprise eight using precise positions and eight using `any`. The recorded replay covers **60,978 original rewrite steps**, plus **128 auxiliary steps**. The auxiliary witness is checked separately and adds no solved original benchmark. All **16 invalid-position controls** must reject, and all **28 regression tests** must pass. The checker prints JSON to standard output and does not overwrite the registry.

These checks verify hashes, rule applicability, allowed positions, repetition counts, and complete-pass endpoints. The implementation supports ground starting terms, including additional constants under the naming convention documented in `TRS_Standard/tools/README.md`, and unrestricted TRS rewriting; it does not implement SLD resolution. It is not a decision procedure for arbitrary witness validity and does not invoke CeTA. See the [tool documentation](TRS_Standard/tools/README.md) for the semantics of prefixing and explicit position choices.

Use the current registry and checker. Old `.legacy-rule-only.json` files and historical witness generators describe earlier formats; do not rerun those generators over the current artifacts.

### 3. Revalidate all established original results

```sh
python3 paper-festschrift_giesl/audit_results.py \
  --project TRS_Standard \
  --ceta "$CETA_BIN"
```

For the reported cohort, expect **29 certificates accepted**, with counts **13 terminating, 16 nonterminating, and 57 unresolved**. The script compares input and certificate hashes with the historical validation records and invokes CeTA for each established result. It writes `evidence/results-audit.json` and `evidence/cohort.json`.

This audit reads the **current** `TRS_Standard/results/summary.md`. It does not independently reconstruct every historical input-correspondence check, rerun proof search, or repeat the review and compilation of all LaTeX transcriptions and their correspondence with the CPF proofs. To reproduce the article's counts, use a checkout retaining the recorded cohort and statuses. A changed summary or changed files can produce different results or a failed assertion; consult the dated records rather than silently replacing the expected values.

The equivalent Makefile target accepts a configurable executable path:

```sh
make -C paper-festschrift_giesl audit CETA="$CETA_BIN"
```

`CETA` defaults to `ceta`, found through `PATH`, so if CeTA 3.9 is installed on your `PATH`, simply run:

```sh
make -C paper-festschrift_giesl audit
```

You can also set `CETA` in the environment; a command-line assignment takes precedence. Paths containing spaces are supported. Relative executable paths are interpreted from the article directory when using `make -C paper-festschrift_giesl`. The Python script also defaults to `ceta` on `PATH` when `--ceta` is omitted. Both entry points run the same audit and regenerate the same evidence files.

### 4. Reproduce the targeted proof review

```sh
python3 paper-festschrift_giesl/check_proof_examples.py \
  --project TRS_Standard \
  --ceta "$CETA_BIN"
```

This script checks correspondence between the ARI and CPF inputs for `gcdhard`, `div_notTermin`, and `emmes-nonloop-ex7_4`, including rules modulo variable renaming, symbol arities, and absence of strategy restrictions. It then expects all three certificates to be accepted and all four retained `gcdhard` negative controls to be rejected. It writes `evidence/proof-rigor-checks.json`.

**Linux and macOS:** `--ceta` accepts an executable name on `PATH` or a path (including spaces); if omitted, it defaults to `ceta`. Use a CeTA 3.9 executable built for your operating system and architecture. The script requires `--version` to return `3.9` successfully; it does not require a particular executable hash. It records the executable's SHA-256, resolved path, version, and host operating system and architecture in the audit report, so different platform builds remain distinguishable. The original-input checks and certificate acceptance/rejection requirements are unchanged.

You can also invoke CeTA directly on either platform:

```sh
"$CETA_BIN" --property SN --answer YES \
  TRS_Standard/results/AProVE_09_Inductive/gcdhard/gcdhard-certificate.cpf.xml
"$CETA_BIN" --property SN --answer NO \
  TRS_Standard/results/AProVE_06/div_notTermin/div_notTermin-certificate.cpf.xml
"$CETA_BIN" --property SN --answer NO \
  TRS_Standard/results/EEG_IJCAR_12/emmes-nonloop-ex7_4/emmes-nonloop-ex7_4-certificate.cpf.xml
```

Each must return `CERTIFIED` with exit code zero. The four negative controls are in `TRS_Standard/results/session-2026-10-19-gcdhard-main/`, with names `gcdhard-*-negative-control.cpf.xml`. Running each with `--property SN --answer YES` should fail validation. They respectively omit subtraction-rule removal, the induction-hypothesis application, the strategy switch, or the required second-argument coefficient. Their rejection tests specific proof obligations; it is not evidence of nontermination.

Direct CeTA invocations check the property of the input embedded in the CPF. They do not replace the targeted script's separate ARI/CPF correspondence checks.

### 5. Compile the article

```sh
make -C paper-festschrift_giesl
```

The output is `paper-festschrift_giesl/main.pdf`. The Makefile configures the supplied LNCS class and bibliography style. Compilation checks document production, not mathematical validity.

## Relocating the artifact and historical paths

Keep the `LLM-TermCOMP/` directory structure intact. The current reproduction
scripts locate bundled inputs relative to their own files or the supplied
`--project` directory; they do not depend on the original author's home or
temporary directories. Both certificate-audit scripts resolve CeTA through
`PATH` or `--ceta`, and `make audit` accepts `CETA` as described above.

Absolute paths remain intentionally in historical logs, JSON audit records,
benchmark transcriptions, and selected historical records. They document where earlier work ran and have not been
rewritten. The witness checker reads the local specification and checks its
recorded hash instead of following the historical registry's absolute path.
The historical invocation in `ceta-reference.md` is likewise provenance;
its new introductory instructions describe current usage.

The supported reproduction entry points are the commands in this README.
Most exploratory generators and article revisions are omitted from this
minimal distribution and are not supported reproduction entry points. Fresh audits record the paths of the environment in which they
run; this does not make those paths prerequisites for later reproduction.

## Scope of reproducibility

The artifact supports replay of the final certificates, the printed examples, and the registered witnesses. The assistant and model are identified as **OpenAI's ChatGPT and GPT-6 Astra**. The artifact preserves exploratory work and provenance, but does not systematically record reasoning settings, other configuration parameters, or a precise model revision for each session. The investigation did not use a uniform resource budget for all sessions. Reproducing the final checks is therefore different from reproducing the entire interactive discovery process. The model is proprietary and may evolve. Incomplete session records do not support reliable per-benchmark statistics on prompts, human interventions, time, or cost; the study does not quantify the assistant's autonomy or establish efficiency gains over work without an LLM.

The 29 certified results are not claimed to be new or the first certified results for these systems. The study did not compare current analyzers under controlled configurations and time budgets. Closely related variants are counted separately: eight of the 16 nontermination results concern `LISTUTILITIES` variants and four concern `emmes-nonloop` examples sharing a proof construction. The 33.7% success rate describes only the selected 86 systems. Counting the eight LISTUTILITIES variants as one group and the four emmes-nonloop examples as another gives 19 groups, including the reused certificate. This is an illustrative regrouping, not a systematic count of independent proof constructions.

The final claims rely on the checker, its formalized methods, the execution environment, and correspondence with the intended input. Finite replay alone cannot establish an infinite reduction. Conversely, failure of a proposed certificate or an auxiliary construction does not refute the mathematical claim.

## Article and NTI

- [Article PDF](paper-festschrift_giesl/main.pdf) and [LaTeX source](paper-festschrift_giesl/main.tex).
- [NTI source repository](https://github.com/etiennepayet/nti). Consult its root README for building and running the solver; those steps are separate from the artifact checks above.
- Étienne Payet, *Non-Termination in Term Rewriting and Logic Programming*, Journal of Automated Reasoning 68 (2024), [doi:10.1007/s10817-023-09693-z](https://doi.org/10.1007/s10817-023-09693-z).

## Building the witness specification

The validated [specification PDF](nonterm-witness/nonterm-witness.pdf), its
[LaTeX source](nonterm-witness/nonterm-witness.tex) and
[bibliography](nonterm-witness/references.bib) are included in Git.
To rebuild it with a LaTeX installation, use the LNCS files already provided
with the article:

```sh
cd nonterm-witness
export TEXINPUTS=../paper-festschrift_giesl/llncs//:
export BSTINPUTS=../paper-festschrift_giesl/llncs//:
pdflatex -interaction=nonstopmode -halt-on-error nonterm-witness.tex
bibtex nonterm-witness
pdflatex -interaction=nonstopmode -halt-on-error nonterm-witness.tex
pdflatex -interaction=nonstopmode -halt-on-error nonterm-witness.tex
```
