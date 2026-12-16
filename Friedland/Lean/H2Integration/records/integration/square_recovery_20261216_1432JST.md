# Square H2 recovery audit — 2026-12-16 14:32 JST

Prior ledger: [14:07 JST](square_recovery_20261216_1407JST.md). The 53/61 accepted cases remain unchanged; no terminal case was newly accepted by the six inspected V6 jobs. 21_23 and 23_24 V6 jobs remain in progress. This is the 61-case research table, not official H2 acceptance.

## Six exact V6 checkpoint audits
All six ZIP SHA256s matched the API artifact digests. 134 new module checks independently matched to source/object/Lean/kernel log hashes, successful return codes and exact dependency pins. The earlier V5 glue lint failures are resolved: both 22_26 and 23_23 advanced past the formerly failed glues. The new failures are all exit -9, corroborated by cgroup kernel logs, not lint or invalid equalities.

| Case | Fresh | Reused | Accepted / V6 closure | Remaining | Failed module | Time s | Row |
|---|---:|---:|---:|---:|---|---:|---:|
| 20_34 | 11 | 274 | 285/406 | 121 | SeedGroup15Part2_10OOMV511 | 32.74 | 6 |
| 21_26 | 12 | 287 | 299/436 | 137 | SeedGroup3Part2_14OOMV612 | 30.889 | 21 |
| 22_25 | 1 | 276 | 277/512 | 235 | SeedGroup4Part2_18OOMV61 | 44.642 | 0 |
| 22_26 | 72 | 337 | 409/621 | 212 | SeedGroup13Part2_19OOMV61 | 31.776 | 7 |
| 23_23 | 37 | 704 | 741/991 | 250 | SeedGroup6Part2_25OOMV60 | 39.64 | 4 |
| 23_26 | 1 | 350 | 351/595 | 244 | SeedGroup0Part2_21OOMV61 | 44.607 | 0 |

V6 expanded closures by splitting multirow checks into singletons, so increased closure counts do not indicate loss of checked proofs. Maximum process RSS is not cgroup peak (some successes exceeded 9 GiB in RSS because file-backed memory is differently accounted). All six -9 journal records explicitly show the cgroup OOM killer.

| Case | Artifact / run | ZIP SHA256 |
|---|---|---|
| 22_26 | [16966930327](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723446939/artifacts/16966930327) | 280477c345634a7f6daafdc56b05c5299a763428a6f3c0b12ea95ec730b8250b |
| 23_23 | [16965476984](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723452122/artifacts/16965476984) | 0c03692cc7598af94fa3f4e7ac7886dc550d7cc30d98ec0aca93190602f61f8d |
| 23_26 | [16965128089](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723458442/artifacts/16965128089) | f9b326c808e019e8dc5f087e6c1fecb37fad536d2c4d48aeb7434035975b0c02 |
| 21_26 | [16966371155](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723461774/artifacts/16966371155) | c01c24a09521daaddaeddc9b8a433552f5fceee47bc6b2c6f94cade7d5e13095 |
| 22_25 | [16964309388](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723467537/artifacts/16964309388) | 9a8b4749c862384f6170fe34c74132d3837eef229691345758d33259e15c9cfb |
| 20_34 | [16965900133](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723472668/artifacts/16965900133) | 876f4c978d7afdfcd44b165517a7db608e691fd30ea65f5376a8f8087617287a |

## V7 recovery
`Friedland/Lean/H2Integration/finite/oom_interval_recovery_v7.py` commit `aa6e99256a91ca28d6296ee561de442bce468512`; SHA256 `526d6e5437899410f39ea3e4e34d7f8874ebeeec58c5acaf31490f0a265e054c`. Remote source bytes compared exactly to local. 1199 unaccepted V6 source pins across six cases; only matching unaccepted direct residual-row theorems are changed. No accepted entry depends on any eligible target. The domain and original row theorem names and statements are maintained. Use proven FinIntervals join/close and explicit finite-index equality; each column piece is at most 128 cells. New names have V7 suffix; pre-existing accepted module bytes and original endpoint remain unchanged. Python syntax, the six archived first-failure source regressions, exact column coverage and nested driver compilation passed. Actual V7 Lean checks remain pending. Expanded closures can be much larger than V6; no evidence yet of completion or official submission resource compliance.

| Workflow | Commit | Run | Initial status |
|---|---|---|---|
| oom-20-34 | `a0f206387830d4ac153a3ad0098022a4cae37908` | [49727056029](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727056029) | in_progress |
| oom-21-26 | `fb9c04412d560289b771a086f3ae19d2f17388e6` | [49727058301](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727058301) | in_progress |
| oom-22-26 | `004e6d3bc7f9172d6a7937349aacf726daf38fac` | [49727062112](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727062112) | in_progress |
| oom-23-26 | `d097fb0250324f43e96caee62385f032c01f3b7b` | [49727065680](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727065680) | in_progress |
| oom-frontier-pair | `69d3c0bd4ef6d6073368dd6551a0b80312920bd4` | [49727068122](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727068122) | in_progress |
| weight-micro | `d52f0a6969dd0a98614b15db79149a7a95cdc6ba` | [49727071000](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727071000) | in_progress |

The six new workflows have 9-GiB research scope and 1500s research checking windows as before. The remaining two V6 runs are [21_23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723442439) and [23_24](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723467537); wait for their receipts before any new transformation. No duplicate job for either. No upstream PR was created. Final integrated dependency replay, axiom audit and official resource validation remain outstanding.