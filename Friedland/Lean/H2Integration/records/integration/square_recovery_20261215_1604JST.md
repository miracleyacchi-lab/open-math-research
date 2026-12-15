# Square H2 recovery — 2026-12-15 16:04 JST

## Scope
Immutable proof source pins: split recovery `34e545de118fe0181659acd2ab9d52558d177fba`, micro recovery (23x23) `46b4162a248a4814ed24cfdcfcbbad9c5575ccc0`. Formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No Lean source, certificate, previously accepted proof, or submission PR was modified.

New case acceptance: 12x26 (SeedGroup27), 14x26 (SeedGroup23); case union 23/61 (16/40 small, 7/21 high). These are research case kernel acceptance receipts, not official Left to Solve final-file acceptance. 15x26 still running at observation. Six other cases stopped on outer timeout 124, not a recorded mathematical checker failure.

## Downloaded delta audit

Each archive was downloaded and hashed independently; every new checked entry's source closure binding and corresponding source, olean and successful Lean/kernel logs/axiom-audit hashes were checked. Total new modules: 181.

| Delta | Actions run | Artifact | Fresh checked | Archive SHA256 | Max measured process RSS GiB |
|---|---:|---:|---:|---|---:|
| 12_26_complete | 49476699746 | 16848668553 | 3 | fb2ad9d44a482c44efce75311216d653453ac94eae8f66f79f6f223cc3b5a745 | 7.415 |
| 14_26_complete | 49477062949 | 16851488157 | 31 | e79e595905a2b9b0859aae1f238874abf65d0ee1b9c5d9cd4a8c3e6a3410d303 | 8.815 |
| 23_23_checkpoint | 49476699746 | 16851620509 | 48 | 579f0014b5a8a81f6399b219385bc0a91cd5f915551a7f9a6416c41954fd27c0 | 6.957 |
| 13_27_checkpoint | 49473263497 | 16849828987 | 3 | c129f822339be93a792ca8a5d4e8ef80d258e6cb0dde1ee54244f097983f94f8 | 2.605 |
| 12_33_checkpoint | 49473263497 | 16851891050 | 45 | d0026567c612451f772a04e96971b3ab6f0798fdc12c6c3616772e1a0088618c | 7.635 |
| 13_30_checkpoint | 49473263497 | 16851558138 | 38 | 520e3c63ae4e939fbe31f0b07fcdc0f51dce200a996c0f0170b9a3f9430672fb | 7.318 |
| 20_20_checkpoint | 49477062949 | 16849754698 | 10 | aff96e4550b34281f0f58d3665f47682138dc3f28db2e201cf8550afbca1f69d | 1.074 |
| 19_23_checkpoint | 49477062949 | 16851614441 | 3 | 555da51d35aee6c7e75f6121f9a31d01e54afad9f0c4effa6db69d8e8659f269 | 1.013 |

RSS is a measured process peak, not total cgroup peak. In particular >=7 GiB has still been observed on research modules; local or research-run success is not evidence that the official combined file meets resource requirements.

## Continuation (not yet verified)
- [23x23 exact checkpoint](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49484646000), workflow-only commit `38972da73a63bee6cc4fe1bd2ab0d88595633d6c`, running at observation. Reuse common, pilot, group5, original micro/layout and run 49476699746 deltas; no source change.
- [Five interrupted cases](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49484658384), workflow-only commit `4a792ebcb15a95051654250c19e12c6690f773c7`, queued at observation. Matrix ordered 12x33, 13x30, 13x27, 20x20, 19x23; exact target-case partial archive plus previous common closure and numerical shards. No full rebuild.
- Both use 900-second outer timeout, 25-minute job cap, single job per matrix, always save delta and diagnostics. Existing workflow template preserved except targeted orchestration. YAML and embedded bash syntax validated before commit. Exact source/dependency compatibility is confirmed by pinned reuse code at run time, not inferred from queued status.

## Submission separation
Existing official pull requests #294544 (rectangular parent) and #296080 (square R3 batch) are independent of these research case runs. No duplicate pull requests or local PC commands issued. Continue to wait for merge, check upstream and official checker constraints before child submission.
