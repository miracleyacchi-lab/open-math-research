# Rectangular H3: actual dependencies, 484-width fragment, and submission boundary

**Not a submission, official acceptance, or full H3 proof.** The two isolated
packaging edits passed Lean and local replay. The flat fragment passed only
the official shared-rule linter. All source files previously verified remain unchanged.

## Fixed official scope (2026-12-17, 08:52 UTC)

* [Strict H3](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.lean#L117-L126):
  strict upper bound; rank is the ceiling at the **literal** format, not a nearby width.
  Factors in Fin(2abc+1) are chosen before the universally quantified complex tensor.
* [Merged split](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.lean#L540-L570)
  + [merged H1](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/proofs/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H1.lean#L1470):
  H3.R1.H2 is the remaining step in that split. This child omits a=4,5 at c=b+1;
  a=4 at b even, c=b+2; a=6 at b even, c=b+4. Do **not** omit them from direct H3.
  The exact child can import the merged split and use its complex common_surjective
  (lines 25–54); direct H3 cannot import the split. No H3.R1.H2 proof or child
  reduction was present in this tree. The old 4,318-byte draft has four new obligations;
  its successful lint in draft_lint.json does not prove any of them.
* [Proof syntax and size](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/tools/lint.py#L857-L917):
  524,288 UTF-8 bytes, no applicable special entry. Exactly the required first import,
  then only Mathlib modules. One step proof must give the literal OMA.solution
  (lines 963–976). The ordinary single-file PR is separate from batch mode.
* [Checker](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/tools/check.sh):
  1,200 s imported build (L152), 1,800 s candidate (L280); trusted target guard and
  propext/Classical.choice/Quot.sound allowlist (L410–429).
  [Shared batch](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/.github/workflows/batch-check.yml#L72-L86)
  uses CHECK_MEM=6G. [Solo retry policy](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/tools/batch_check.sh#L541-L561)
  defaults to 13G when caps apply, not a universal allowance: ambiguous import-build
  failures qualify on overlap. The [ordinary single-file job](https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/.github/workflows/check-proof.yml#L23-L50)
  has 60 min total, not a separate 6G cap. Consult pin.json for all 17 checked
  Git blobs, SHA-256, formal-conjectures and Mathlib versions.
* [Previous run](https://github.com/miracleyacchi-lab/open-math-research/blob/e4b2cfbb68befb44619f5cfba7a6447e4e249734/Friedland/Workstreams/RECT-H3/2026-12-17/LeanWave105Addendum/SubmissionDryRun/CHECK_RESULT.json):
  cold outer timeout 124 at 1,199.99 s; warm exit 2, verdict fault, 511.13 s inside
  build of 513.39 s total. The actual failed ancestor is **.R1.H2.R2**, 440,726 B,
  Lean exit 137 (consistent with SIGKILL; OOM not established). The candidate and
  axiom audit were not reached. No peak RSS retained. The copyright warning is not
  the reported failure. No repeat of that heavy build here.

## 484 widths and recorded costs

For a=23, b even in [564,1530], c=b+24, the actual GridSpan chain imported
144 existing and six changed modules. Successful changed-stage wall-time sum:
23.8796 s Lean (max 3,249,084 KiB) + 38.3053 s leanchecker (max 2,775,120 KiB).
This excludes queueing, failed attempts and cold builds. measurements.json records
selected successful runs from the six work areas, direct imports, transitive source
bytes, source/object/dependency fingerprints and *reported* axiom checks only.
File reachability is not declaration necessity. Literal107 has 425 modules and
4,212,334 raw bytes versus OfficialCore107's five, 24,957 B. Do not package all
of Literal107. Move large cases below an approved reduction or prune first.
No change to the number of universally proven PaperInputs is inferred.

On the 484-width closure alone, stripping research imports and diagnostic prints
left eleven shared-rule lint errors: nine suppressed style warnings, one nonallowed
instance attribute, one file-wide option. The generator confines the recursion
setting to one theorem, drops style suppressions, and uses a transparent abbrev
for pivotFintype97. Raw 496,075 B → 480,147 B in the **fragment**, before an
official import and proof; this is not a measured speedup or assurance the whole
file elaborates. Two altered copies were individually compiled and replayed against
the existing imports (adaptations.jsonl). Combined namespace effects, all downstream
rechecks, final statement guard, full kernel replay and official checker remain open.
leanchecker -v trusts imports, and is not an independent checker implementation.

## Reproduction

Use Python 3.10+ on Linux. Set OMA to the trusted official checkout at pin.json,
RESEARCH to open-math-research (old files from 53cb39adbdab13938d59043c48fdb7ce2bc1578b),
R and S to flat source directories for the new interval and scalar files, and
TMP to fresh scratch space. Run from this directory:

    sha256sum -c SHA256SUMS
    python3 stage_484.py "$OMA" "$RESEARCH" "$TMP/fragment" --from-dir "$R" --from-dir "$S"
    python3 check_target.py "$OMA" "$CANDIDATE"

The second command prints fragment484.json; the third is a pinned, isolated lint
preflight for the direct/child step or the pinned old draft (set CANDIDATE to the
Wave100 UnsubmittedDraft/reductions file for draft_lint.json). Six negative checks:
modified draft, disabled runner, wrong step proof and oversized input for both step
IDs were refused. The script neither submits nor modifies an upstream tree.
Only on a suitable dedicated machine, add --fc "$PRIVATE_FC" --out "$TMP/check"
to run the unmodified heavy checker against a **disposable private** FC tree with
warm dependencies. The 14 GiB available-memory preflight is a local precaution,
not official policy. Recheck live tree, rules and timing before any actual filing.

Development only, with exact compiled LEAN_PATH, pinned tools on PATH and the same
shared lock as the other Lean jobs:

    python3 check_delta_copies.py "$TMP/fragment" --lock "$SHARED_LOCK"
    python3 delta.py --mathlib "$MATHLIB" ThirdRobustGrid107 Interval484Rank107 > "$TMP/base.json"
    python3 delta.py --mathlib "$MATHLIB" --baseline "$TMP/base.json" ThirdRobustGrid107 Interval484Rank107 > "$TMP/now.json"

delta.py invokes lean --deps, not elaboration, for already-built flat modules.
Supply --sources DIR when sources are separate. It hashes transitive local source,
object and resolved dependency identities; external direct imports and toolchain are
fingerprinted, not recursively rebuilt. Trust only a known-good baseline. The
changedIncludingConsumers list (exit 3 for a terminal mismatch) identifies what
to rebuild in dependency order. On 149 local modules, an unchanged rerun marked none;
an isolated comment edit in ThirdOwnerGroups107 marked exactly that file and
ThirdRobustGrid107. A newer file timestamp alone is advisory: the restored
EarlyHallPacketPlan96 / EarlyThirdGapFrame96 pairs matched the old sources and
objects byte-for-byte. Hash comparisons are not substitutes for independent final checks.
