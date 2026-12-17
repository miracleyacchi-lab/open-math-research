# Rectangular H3: pinned submission and 106-run package check

**No formal submission, verified official H3, or full flattened compilation.**
This is a research preflight accompanying the already verified interval modules.

**Official snapshot.** On 2026-12-17 09:09 UTC, main was
[`764a9eed`](https://github.com/lefttosolve2/open-math-agents/tree/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726).
The [existing H3.R1 split](https://github.com/lefttosolve2/open-math-agents/blob/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.lean#L540-L569)
and H3.R1.H1 proof were present, but not H3.R1.H2 or a new split of it. Relative
to the last check, the only change in the previously pinned source files was
[batch PR discovery](https://github.com/lefttosolve2/open-math-agents/blob/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726/tools/batch_check.sh#L635-L1050),
not build or checker limits. [Source cap](https://github.com/lefttosolve2/open-math-agents/blob/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726/tools/lint.py#L857-L917)
still 524,288 B for these steps. [Checker](https://github.com/lefttosolve2/open-math-agents/blob/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726/tools/check.sh)
still caps imported build at 1,200 s and candidate at 1,800 s. The batch
memory cap is 6G for concurrent checks and 13G by default on eligible solo
retries, not a promise of a solo retry. The [warm job](https://github.com/lefttosolve2/open-math-agents/blob/764a9eedbbce5b5e21ae15cdb2ea269ca78b3726/.github/workflows/warm-lean-cache.yml#L1-L13)
prewarms its pinned FormalConjectures/Mathlib stack; warming that stack
does not establish that heavy merged OMA reductions are already built.
See pin.json for the exact checked inputs. No PR was opened.

**Compressed certificate.** For the already compiled `catalog_grid`, the
reconciler matched all 155 local source/object SHA-256 pairs, exact imported
local paths and topological edges using `lean --deps`, and hashed 39 direct
external objects. It did not elaborate or rebuild any proof. The experimental
standalone package omits the reporting-only `ThirdRunCount107`, strips
diagnostic prints and lint suppressions, and replaces the one non-allowed
instance attribute with the previously individually tested transparent
abbreviation. Git-sourced dependencies all remain unchanged. The normal
source closure takes 521,787 B; the deterministic presentation fragment is
505,459 B, leaving 18,829 B before the full step statement/import. The
official `lint.py --code` passes on the fragment. This is static evidence,
not proof that the anonymous sections and math imports of the fragment
elaborate together or meet the official checker limits. No file containing
an `OMA.solution` claim for the open H3 was produced.

**New proposed split.** The exact 4-hypothesis plateau-endpoint draft
(SHA-256 `f4e11ff6a4e5298c544f256965499224cd70335c4fca82e57201fed317720441`)
passed the official reduction linter (reduction_lint.json). This is not
acceptance. A separate local resource probe attempted to elaborate the
candidate with the literal H2 definition copied into a local namespace,
using the exact cached **R1** grid lemma. It reached a conservative 90 s
limit without a verdict; real R2 and its descendants were not rebuilt.
It establishes neither the official ancestor cost nor an OOM. A lower
cost seen earlier for the research copy CapReplay107 (3.172 s Lean +
10.027 s leanchecker) does not include the true ancestor chain, and
public CI acceptance cannot be inferred from it. Keep the previous
R2-boundary diagnosis from Wave107: exit 137 in imported build; cause
not determined. Future heavy check only once on a suitable isolated
machine with pinned libraries, measure both imported build and candidate
stages, record both the guard result and the complete axiom report.

## Repeat only the lightweight checks

On a matching already-built graph, set LEAN_PATH, Lean on PATH, OMA to
official source, RESEARCH to sources pinned in catalog.deps.tsv
(old tree `53cb39adbdab13938d59043c48fdb7ce2bc1578b`), RUNS, ROUTE,
SCALAR to directories holding the local source modules, and SCRATCH
to a fresh writable directory:

    sha256sum -c SHA256SUMS
    python3 reconcile.py catalog.deps.tsv
    python3 stage_run_grid.py "$OMA" "$RESEARCH" "$SCRATCH/catalog-fragment" --from-dir "$RUNS" --from-dir "$ROUTE" --from-dir "$SCALAR"

Use extra --from-dir flags for restored dependencies if RESEARCH is a
bare checkout. Neither command starts an elaboration job or modifies
an upstream repository. `catalog_reconciled.json` is experimental
object provenance, not a substitute for independent final kernel checks.
