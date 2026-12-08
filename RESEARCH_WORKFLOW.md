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

The environment smoke check passed on run 47010898739. The first migrated research batch passed on run 47012643505 (head 394fa1556a4ea42b776148da89e6d0c627aa46e5). See VERIFICATION_BATCH_20261203.md. No open conjecture is thereby solved. Both active research automations and the December 13 comparison use this repository. During the migration, old-repository Contents API requests returned 429; avoid repeated requests after a new rate-limit response. Use the bounded migration plan for local exact-blob recovery, not a whole-repository diff.

## Lightweight formal submission transport (2026-12-08)

Use [tools/submissions/submit_packet.py](tools/submissions/README.md) for already reviewed, additive-only packets. Validate offline first; `--prepare` fetches only official upstream `main` with `--depth=1 --filter=blob:none` and prepares an isolated local commit. `--submit` requires the reviewed digest and PR body, uses a dedicated fork branch, and verifies every submitted blob. This does not run Lean, acquire a lease, or establish official acceptance; check target eligibility and the official checker separately.

Retain the same branch and work directory after an interrupted write. The helper checks for an existing matching PR before writing, refuses unexpected saved/live head changes, serializes one work directory with an exclusive lock, and stops on 429, 5xx or timeout without automatic retries. The [existing Friedland PR #227367](https://github.com/lefttosolve2/open-math-agents/pull/227367), branch `friedland-h1-main-20261208`, must not be resubmitted under a new branch.

Selective authenticated Git/API operations succeeded on December 8 even though earlier Contents API requests returned 429. This is evidence that this submission route worked, not that the rate limit has permanently disappeared. Avoid all-branch fetches and large source uploads through JSON APIs. Preserve the old fork's unique commit history and cited verification runs. See the [cleanup report and reversible ref archive](maintenance/2026-12-08/submit-cleanup/REPORT.md); the small submission workspace is separate from the repository's historical storage size.


<!-- legacy-storage-migration-20261208 -->
## Legacy research source references (2026-12-08)

Resolve old-fork research branch citations through the [migration record](maintenance/2026-12-08/legacy-storage-migration/README.md) and [exact-tip map](maintenance/2026-12-08/legacy-storage-migration/SOURCE_REDIRECTS.json). Check the archive publication and restoration status before using the archived history, then use the original commit and path. Keep historical reports and source bytes intact; append navigation notices to current ledgers. The migration record also identifies retained formal-submission and open-PR refs.
