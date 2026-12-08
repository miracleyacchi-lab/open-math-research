# Lean verification

This is a lightweight research verifier, not a replacement for the official Left to Solve checker.

- Lean: `leanprover/lean4:v4.33.1`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Use `ResearchVerification/` for active verification modules. Import each active module from `ResearchVerification.lean`; use the `ResearchVerification` namespace for audited declarations. Keep archived, conflicting, incomplete or unported snapshots under their original research directories, outside the verification target. An imported archive must be deliberately ported and audited before it can count as a verified proof.
- The initial smoke theorem is only a test of the infrastructure. It proves no open conjecture. A successful workflow refers only to its commit and the active imported modules. It does not certify every archived file.
- The Lean action checks the build, rechecks compiled root modules, and audits declarations in the ResearchVerification namespace against the allowed axioms. Declarations outside that namespace are not covered by the namespace audit; verify each actual submission theorem's dependencies and exact statement separately, including the official checker.
- Automatic and manual jobs are deliberately skipped while the repository is private, to avoid hosted-runner charges. Once the repository is public, manually dispatch the workflow once to initialize the test. Standard public hosted runners are used, with read-only token permissions and no deployment or submission side effects.
- GitHub cache is enabled for Lake build products and Mathlib dependencies. Do not commit cache files.
- Run `python3 scripts/lean_preflight.py` before publishing. This checks version pins and the complete active import inventory without needing Lean. It does not compile proofs. With Lean available, run `lake exe cache get` then `python3 scripts/lean_preflight.py --build`; the latter preserves CI's `lake build --wfail`. Use `lake env leanchecker ResearchVerification` for the separate environment check. Keep research and official validation results distinct.

The environment smoke test passed in [run 47010898739](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47010898739). The first research batch passed in [run 47012643505](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47012643505) at commit `394fa1556a4ea42b776148da89e6d0c627aa46e5`: 20 research theorem declarations in six files and 26 audited declarations (including other generated/supporting declarations), all within the three-axiom allowlist. This is not official acceptance. Archive-only source changes do not trigger a build; active verification modules and environment/workflow changes do.

## Publishing a complete verification update

New modules and their `ResearchVerification.lean` imports must reach `main` in
the same commit. Adding a module in one commit and its import in a second commit
produces a real incomplete verification target, even when the delay is seconds.

1. Place deliberately active proof sources under `ResearchVerification/`. Keep
   drafts that are not ready for verification in the relevant research directory.
2. Run `python3 scripts/lean_preflight.py --sync-imports` locally to append any
   missing active imports. Review the root diff. The helper never removes an
   import or changes a proof; duplicate and stale imports require explicit repair.
3. Run `python3 scripts/lean_preflight.py --build` with the pinned Lean environment.
   Fix deprecation warnings, unused tactics and proof errors rather than disabling
   `--wfail` or the corresponding checks. If Lean is unavailable, record the
   result as uncompiled and wait for the CI result before claiming verification.
4. Commit all new modules, the root imports and related corrections atomically.
   Through the GitHub API, create one tree and commit containing all changed
   files, then advance the branch with the expected previous SHA. Do not use
   sequential per-file Contents API writes for this operation.
5. Read back the committed files and inspect the workflow for that commit. A
   pending or cancelled job is not a verification success. Do not retry an old
   failing commit after a later commit has already fixed its source.

The main branch's running check is allowed to finish when a newer commit arrives;
GitHub keeps at most one pending run for the group, so the newest pending main
commit is checked next. PR updates can still cancel obsolete PR checks. The job
summary records the verified commit, active module count and a SHA-256 of all
active source and dependency inputs. The strict build, kernel recheck and axiom
allowlist remain mandatory.

## 2026-12-08 failure audit

The [machine-readable audit](Verification/2026-12-08/lean-ci-failure-audit.json)
records all 29 failed runs among the most recent 100 runs inspected, covering
2026-12-07 00:22 to 2026-12-08 03:23 UTC. There were 38 successes, 29 failures,
32 cancellations and one queued run at inspection time.

- 20 failures were missing active root imports, caused by publishing a module
  separately from its root registration.
- 6 failures were warnings correctly promoted to errors by `--wfail`, including
  deprecated `push_neg` and redundant or unreachable tactics.
- 3 failures were actual Lean tactic/proof errors (`unsolved goals` or a tactic
  applied after all goals had already closed).

No dependency download, cache or toolchain failure was identified in those 29
failed logs. The existing proof corrections had already passed in
[run 47978374416](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47978374416)
at `9c45ab6cbb1dc2d82f1226f1c768a4fbe9482f4c`, with 1723 declarations audited
within `[propext, Classical.choice, Quot.sound]`. This audit concerns the observed
window and does not establish that every historical environment was healthy.

The shared preflight script, its regression checks, atomic publication rule and
main concurrency change address the recurrence. The CI-only patch passed all
gates in [run 47983018610](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/47983018610):
260 active modules, 1724 audited declarations, input fingerprint
`bf65c61db819d133fb1dc84075e63915c8825e5e41a495e7b65be6b58306619b`.
The PR head was `e06cae65b0cea205171d562783c95879cc14f7bc`; Actions verified
the test-merge commit `8c996a9d0c3d5fa7851dbbfe3ae7b499aa2541b4`.
This does not certify later module additions. The final branch's exact check
is linked in [PR 1](https://github.com/miracleyacchi-lab/open-math-research/pull/1).
Passing Python preflight tests alone is not a Lean verification.

## 2026-12-08 research repository storage guard

Keep the shared research repository lightweight and independently reproducible. Before publication, read the [storage policy and compact recovery example](Friedland/Research/2026-12-08/compact-certificate-recovery/README.md), and run `python3 scripts/research_storage_guard.py` on the staged diff (or use `--base <previous> --head <candidate>`). For Git API publication, perform an equivalent exact check of the changed blob sizes and forbidden generated files before advancing main. The default budgets are 512 KiB per new/changed file, 2 MiB per commit of distinct changed uncompressed blobs, and review when reported repository size reaches 100 MiB; existing large ledgers have a narrow append-only exception. Keep unique handwritten mathematical/Lean sources and compact generators, but do not commit repeatedly generated certificates, binaries, caches, archives or raw CI logs; preserve irreproducible artifacts with verified independent backups. Do not delete or rewrite historical commits. Avoid repeated API calls on errors. The guard is not yet a CI gate and does not replace the mathematical or Lean checks. These are project safeguards, not GitHub limits.
