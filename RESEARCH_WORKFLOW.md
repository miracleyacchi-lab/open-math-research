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


<!-- 2026-12-09-repository-policy -->
## All-research storage and submission policy (2026-12-09 JST)

This is the shared current rule for every active mathematical research, formal-verification and progress-comparison task. It supplements (and does not weaken) the existing accuracy, attribution, permissions, Lean, and official-checker requirements.

1. **Research home:** `miracleyacchi-lab/open-math-research` `main` is the sole ongoing shared research workspace for Friedland, Erdős 1052 and OtherProblems. Store concise reproducible source, proof, ledger references and verification there. Re-read the newest `main` and ledger before writing; preserve other researchers' commits, and follow the storage guard, atomic Lean import and checker requirements above. No bulk upload of generated matrices, dependency caches, old fork snapshots, binary outputs or credentials.
2. **Submission-only fork:** `miracleyacchi-lab/open-math-agents` is retained for official Left to Solve PRs, exact target/checker reads and fixed provenance only. Avoid routine clone/fetch/push of its entire history; do not add day-to-day research there. Use reviewed additive-only packets and `tools/submissions/README.md` with shallow/partial official-main fetch, SHA-256/blob manifest audit, a single isolated submission branch, and idempotent PR lookup.
3. **Protect existing dependencies:** The audited legacy-fork inventory was 74 retained heads and 5 prerequisite tags after migrating 147 archive-only heads. Do not casually delete, move or rewrite these refs, break open PR head/base, remove signed/official proof evidence, change Git ancestry, force-push or erase verification evidence. Re-evaluate against current live refs and PRs before *any* later cleanup. Never delete the official PR #227367 head `friedland-h1-main-20261208` (SHA `ef1abcded67a8b11f5586d5a1f2ceaf41b4bac8f`) while in use or submit the same 98-file packet again.
4. **Archive before removal:** Historical research branch names, exact tip mappings and reproducible restoration information are in [the legacy migration record](maintenance/2026-12-08/legacy-storage-migration/README.md), [source redirect table](maintenance/2026-12-08/legacy-storage-migration/SOURCE_REDIRECTS.json), and [public Release](https://github.com/miracleyacchi-lab/open-math-research/releases/tag/legacy-research-archive-20261208). Consult the SHA-specific restore verification before treating an old branch as archived. Keep originals of source and attribution records; future branch cleanup requires proof of independence from every live PR and recorded verification dependency.
5. **API and storage discipline:** On HTTP 429, 502, other 5xx or timeout, stop automatic repeated attempts; save a resumable record, do not mutate another branch as a fallback, and resume only with a fresh expected-head read. Separate measured Actions-artifact bytes, ref counts, repository-size metadata and actual Git object reclamation; do not infer disk reduction from deleting branch names alone.
6. **Reporting:** Distinguish mathematical lemma/proof, conditional implication, staged/local Lean compilation, official exact-target verification, accepted verdict and merge. A submitted batch is **not** an accepted proof. Report a percentage only with an explicit finite denominator; the full arbitrary-dimension Friedland conjecture has no defensible work-percentage denominator.

This policy must be read together with the current problem ledger at the start of each relevant task. It does not alter task frequency, mathematical goals or authorized production operations.


<!-- friedland-exact-workstreams-20261209 -->
## Friedland exact-target routing and concurrency policy (2026-12-09 JST)

For every new Friedland research/formalization turn, start from [Friedland/README.md](Friedland/README.md), [Workstreams index](Friedland/Workstreams/README.md) and [exact target registry](Friedland/Workstreams/targets.json). The former square H2, current rectangular H2 and current rectangular H3 are different official IDs; the alternate R2.H3 is also distinct. Bare H2/H3 labels never suffice. New records must be uniquely named packages under the appropriate Workstreams route and include TARGETS.json, PROOF.md, separated verification statuses, and pinned dependencies. Use RECT-SHARED or SHARED-GEOMETRY once for shared lemmas, with exact target IDs; link rather than duplicate.

This supersedes the previous instruction to append every new Friedland result to the common LEDGER.md or use the old date-only Research paths. Preserve the historical ledger and files without moving, rewriting, or racing daily appends. Do not mutate a package owned by a concurrent worker; publish a new unique package linking prior evidence, or reconcile against fresh main with expected-head nonforce update. Keep stable index files unchanged except for actual routing changes. Run scripts/friedland_workstream_guard.py and the existing storage guard. For new active Lean modules use route-specific subdirectories/namespaces under ResearchVerification/Friedland while preserving the audited ResearchVerification namespace and atomic root imports. Existing active modules stay in place. The strict Lean checks and official submission rules are unchanged. This classification does not certify a conjecture, change task schedules, or broaden authorization.

<!-- square-h2-proof-first-20261211 -->
## 正方H2の既存証明優先・形式化方針（ユーザー明示指示）

正方H2の提出作業では [正式な移植方針](Friedland/Workstreams/SQUARE-H2/FORMALIZATION_POLICY.md) を必ず最初に読む。既存原稿の忠実なLean化、全体のコード完成、厳密検証・提出を優先し、不要な新証明・係数探索・再計算を行わない。自動研究への委任に置き換えない。この規則はSQUARE-H2の形式化に限り、他問題の探索や既存タスクのスケジュールを変更しない。
