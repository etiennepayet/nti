# Current position-set witness workflow

Normative source: `../../nonterm-witness/nonterm-witness.tex` (relative to this directory). [Extension report](../results/session-2026-10-24-position-sets/session-report.md), [current registry](../results/witness-format-v1/current-witness-registry.json).

All 16 original witnesses are complete: eight precise-position witnesses and eight `any` witnesses. The extracted-base auxiliary remains auxiliary only. The ex7_4/ex7_9 synchronized witnesses are retained.

```sh
python3 -B tools/check_nonterm_witnesses.py
python3 -B -m unittest discover -s tools -p 'test_nonterm_witness.py'
```

The checker locates the artifact relative to its own script, independently of the working directory. It reads the specification from `nonterm-witness/nonterm-witness.tex` in that artifact and checks the recorded hash; the absolute specification path retained in the historical registry is not used to locate the file.

The checker reads actual current witnesses, verifies specification/input/CPF/witness/evidence hashes, replays original rules and checks complete-pass endpoints. Corrupted positions must reject. It neither runs CeTA nor decides arbitrary nontermination. Universal validity rests on the documented induction or loop proof; finite traces alone are insufficient.

## Syntax and semantics

TRS witnesses have `rewriting_strategy: "no_strategy"`, `start`, `stem`, `loop`, `loop_prefix`. A step `(rN,p)` denotes a singleton position if p is `root` or a positive dot-separated path, or all positions if p is `any`. Rule N is the one-based original textual rule index. No position lists or regular expressions are accepted. The prefix itself is precise, never `any`.

During complete pass k, ALL sets are prefixed by q^k. Thus `any` means any applicable position inside the subterm at q^k, not elsewhere in the term. The stem has no added prefix. The first block executes positively, the others zero or more times, with finite counts. A valid witness requires existence of an infinite execution, not success of every choice. Logic programs require an empty prefix and atom indices; this local implementation does not implement SLD resolution.

`nonterm_witness.passes(..., choices=...)` accepts one absolute concrete position for every executed step, including precise entries and the stem. It checks membership in the allowed prefixed set and rule applicability. Choices are mandatory when `any` is executed; no greedy rewriting is used. Extra or missing choices reject. Current `any` witness sidecars name `witness-position-choices.json`, containing concrete choices, repetition counts, original trace provenance and independently recorded endpoints. These finite choices are verification evidence, not extra normative witness fields.

The implementation currently supports ground starting terms and unrestricted TRSs. Additional constants are accepted in `start`: an undeclared bare name must match `[a-z][A-Za-z0-9_]*` and must not be a variable name occurring in the input rules. For example, `f(fresh)` is accepted when `f` is unary and `fresh` is neither declared nor an input variable. An unknown `X` or `_X`, and an input variable such as `x`, are rejected rather than interpreted as constants. Already declared symbols retain their declared arities, regardless of capitalization. New symbols with arguments are rejected. No input bytes, rules or declared arities are changed; the additional constants participate in matching and substitution as ordinary constants.

ARI bar quoting is accepted in witness terms: `|0|` and `0` denote the same declared symbol, as do `|f|` and `f`. Quoted names are read as single symbols even when they contain spaces, commas or parentheses. Quoting does not change symbol arities or turn input variables into constants; the same additional-constant naming checks apply after removing the delimiters. The exact input bytes are still used for `input_sha256`.

This naming convention belongs to this ground-term reader, not to the general JSON specification. Direct callers of `parse` should pass `variables=rule_variables(rules)`; `passes` does this automatically. Ground starts and unrestricted TRS rewriting remain implementation limits, not restrictions of the mathematical format.

## Historical evidence

Initial position-only migration and synchronized-update reports are snapshots of earlier specifications. Old `.legacy-rule-only.json` files, candidate files, generators and validation logs remain historical. Do not rerun old publication scripts over current artifacts. Use the current checker above. The registry and current per-benchmark position-validation sidecars supersede previous witness-only hashes and missing-deliverable statements. Existing CPF acceptance evidence remains applicable to the unchanged certificates.

Latest source refresh: [notation harmonization review and complete revalidation](../results/session-2026-10-24-notation-revalidation/session-report.md). All sixteen witnesses remain conformant; the current registry pins the refreshed source hash.
