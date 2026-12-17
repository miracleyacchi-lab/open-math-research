Checker main pinned at 4a07ee3bf40782e575ca122ebe96af874212ac76.
Formal Conjectures commit from its unchanged catalogue:
9097e2f90e66d2f6244209cb1c07f7120d17ec53.
Toolchain Lean 4.33.1; Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
Exact archived reduction draft is from LeanWave100/UnsubmittedDraft/reductions
on research commit e793db9994df1f3a5f4ac3e7e079fa24023b20b2. Its
SHA256 is in CANDIDATE_SHA256. Every local checker tool, catalogue and
the four actual merged prerequisite reduction blobs in UPSTREAM_SHA256
were checked with git hash-object against the pinned checker git tree.
The preserved run uses unmodified official tools/check.sh with merged
dependency lint enabled; one allowed CPU, one Lean thread, no local edits
to archived proof dependencies. The only FC project edits are made by the
official checker when staging the merged libraries. The Lake project reuses
the exact pinned cached Mathlib packages. Restart command: bash REPLAY.sh.
This is a local checker dry-run of a reduction only, not a proof of its four
subgoals and not a public submission. Check verdict-current.json and
check-current.exit for an actual result; lint-current.json is lint only.
