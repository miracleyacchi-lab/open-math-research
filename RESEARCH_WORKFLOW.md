# Research workflow

- This public repository stores Lean source code, research ledgers and small verification records. The original open-math-agents repository remains the official submission environment.
- Use independent directories `Friedland/`, `Erdos1052/`, and `OtherProblems/`.
- Each problem ledger records exact statements, assumptions, proofs, source commits, Lean status and remaining gaps. Never label an uncompiled proof as verified.
- Keep Mathlib and Lean toolchain versions aligned with the official checker before formal verification. Do not commit dependency caches, build artifacts, credentials or unrelated source files.
- Re-read the relevant ledger before editing; use the current file SHA for updates and resolve concurrent changes without overwriting other researchers' work. On HTTP 429, stop repeated attempts and retain local work for later synchronization.
- User authorization reconfirmed on 2026-12-08: publish ordinary, compact research progress to this repository's `main` without asking again. Keep proof sources, concise provenance and reproducible checks; do not import the old repository wholesale or accumulate large generated payloads. Run `scripts/research_storage_guard.py` before publishing and preserve concurrent changes. This authorization does not permit labeling an open conjecture as proved.
- Formal submissions must be checked against the official problem statement and checker in the original repository.
- Publish active Lean source additions and all matching `ResearchVerification.lean` imports in one atomic commit. Run `python3 scripts/lean_preflight.py --sync-imports`, review the diff, and run `python3 scripts/lean_preflight.py --build` when Lean is available. With the GitHub API, use a single tree/commit plus an expected-head branch update, not separate per-file commits. Never suppress `--wfail`, the kernel recheck or the axiom audit to make a run pass. See `VERIFICATION.md` for the diagnosed 2026-12-08 failures and the complete publication procedure.

## Connectivity check

Created through the GitHub connector on 2026-12-03 (JST). Initial read-back succeeded. This revision tests subsequent update and read-back.

## Current operation

The environment smoke check passed on run 47010898739. The first migrated research batch passed on run 47012643505 (head 394fa1556a4ea42b776148da89e6d0c627aa46e5). See VERIFICATION_BATCH_20261203.md. No open conjecture is thereby solved. Both active research automations and the December 13 comparison use this repository. Old-repository Contents API still returns 429; avoid repeated requests. Use the bounded migration plan for local exact-blob recovery, not a whole-repository diff.
