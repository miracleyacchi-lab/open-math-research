# Square H2 recovery audit — 2026-12-16 14:47 JST

Follow-up to [14:32 JST](square_recovery_20261216_1432JST.md). Scope: 61-case research table, not the final official H2 theorem. The prior 53 accepted cases remain accepted. Two remaining V6 results were audited against exact artifact digests, module source/object/Lean/kernel logs, return codes, and dependency hashes. 125 additional module checks (259 total across all eight V6 receipts). No new terminal case accepted yet.

| Case | Fresh | Reused | Accepted / V6 closure | Remaining | Stop |
|---|---:|---:|---:|---:|---|
| 21_23 | 27 | 306 | 333/446 | 113 | checking window timeout, no recorded failed module |
| 23_24 | 98 | 247 | 345/596 | 251 | SeedGroup2Part2_23OOMV61: -9, 33.137s, kernel cgroup OOM, residual row 0 |

| Case | Artifact / run | ZIP SHA256 |
|---|---|---|
| 21_23 | [16966393533](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723442439/artifacts/16966393533) | 2cc53c2674b92ce27ff166b561a3d91f14f8b9ae454d96b342c9ada8b69e40dc |
| 23_24 | [16966309245](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723467537/artifacts/16966309245) | fbfc1469fbb5491a74934937324245655fd77b9b0d4e8481bc7f1eeb3b1605ec |

## Recovery changes
21_23: same V6 source pin, no Lean changes, add only newest exact receipt. Research-only checking window extended from 1500 to 3000 seconds (job 65 min) because prior stop was timeout rather than proof failure. This does not change official submission limits.
23_24: `oom_interval_recovery_v8.py` commit `76baee449e470295ef733819a5947516c17ae764` SHA256 `440adfb9b4d455725760499e00052856bc99aa4d63efa77d91b2d45811488c61`. Extends the exact V7 transformation to 251 unaccepted 23_24 source pins, does not modify six already-running V7 transformations or 21_23. Failed row 0's 1176-column domain is partitioned into 10 leaves of at most 128 columns. Exact first-failure source regression, original theorem statement, unchanged non-target bytes, and nested driver compilation passed; Lean checks pending. Separate workflow avoids changing running 22_25 job.

## Full source preflight
Across all eight complete V6 partial receipts, 2058 distinct checked module records with 142 shared module names; no conflict in source hash, object hash or dependency-object mapping. Source pin set `frontier_checked_source_pins_20261216_1445JST.tsv`, commit `171aa3ed99bdbb7c82dc8d8626cac708879ca3d7`, SHA256 `233316a0afa9fa37536ee754a4081c242ccf0fd7b1f2d7d8ed9cc8ad5aaaf889`. Remote bytes matched local file exactly. Full source preflight generates original 61-case closure using V8 `--finish` without `--check`, checks every one of those 2058 source hashes and original endpoint Git blobs, and records closure without recompiling accepted Lean objects. This proves only source compatibility if it passes; it is **not** the final kernel/axiom check. Other 53 accepted-case artifacts still require full dependency-closure replay audit.

## Current runs
| Case / stage | Commit | Run | Initial status |
|---|---|---|---|
| 21_23 | `4d2beea82b3a48f623491493c472191b0000d77c` | [49729151132](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729151132) | in_progress |
| 23_24 | `51cc8d208bd1e0bc63c5df6633bc35ab150dad4b` | [49729153828](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729153828) | in_progress |
| source-preflight | `0bb39018705f7df24854a9376e34fe90580c5352` | [49729236932](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729236932) | in_progress |

Six earlier V7 checks remain in progress:
- [49727056029](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727056029): verify (20_34), in_progress.
- [49727058301](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727058301): verify (21_26), in_progress.
- [49727062112](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727062112): verify (22_26), in_progress.
- [49727065680](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727065680): verify (23_26), in_progress.
- [49727068122](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727068122): verify (22_25), in_progress.
- [49727071000](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727071000): verify (23_23, aa6e99256a91ca28d6296ee561de442bce468512, oom_interval_recovery_v7.py), in_progress.

All eight unresolved cases are now being checked. No accepted proof source changed, no upstream PR created. Final combined kernel replay, official axiom audit and submission-resource compliance remain pending.