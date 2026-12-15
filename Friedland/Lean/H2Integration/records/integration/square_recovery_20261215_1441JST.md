# Square H2 recovery ledger — 2026-12-15 14:41 JST

Scope: kernel verification of the 61-case archived integration table, **not** acceptance of the official final square H2 theorem. Sources are pinned to the existing original recovery driver and archived case catalog. Do not count generated modules, failed runs, or partial checkpoints as completed cases.

## Accepted case union (20 distinct)
| Evidence run | Cases |
|---|---|
| [49330787834](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49330787834) | 13_108, 9_28, 8_34, 11_26, 10_36, 10_24 |
| [49414993222](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49414993222) | 8_33 (anchor), 13_258, 13_153, 20_21, 18_21, 16_20, 14_22, 14_23, 10_76, 11_23 |
| [49438594166](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49438594166) | 11_31, 13_24 |
| [49465966557](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49465966557) | 12_25, 13_23 |

New proof logs for 12_25 and 13_23 list only propext, Classical.choice, Quot.sound. The artifact receipts were independently matched to the source/object/Lean/kernel/audit log hashes. 14_21 timed out (exit 124) with no recorded check failure and its 29 new checked modules are retained. 23_23 stopped at layout (exit -9 under the 9 GiB resource scope); it is not accepted.

| Artifact | ID | SHA256 of downloaded ZIP | New checked modules |
|---|---:|---|---:|
| square-h2-small-12_25-1 | 16845012636 | 65f9367533732bc60789ea896e93c47a7bc740c3e2e3255fa648e6e1f9a08d06 | 28 |
| square-h2-small-13_23-1 | 16846066021 | c47bde4874f3a024d02fb674e263036b86f683b6f8b52f70ffb8f4caadc1c6bd | 29 |
| square-h2-small-14_21-1 | 16847256128 | 5af36cd88ae14c765464637f28ee5a52b5cf590d5a384760e8f21160ae5b1dba | 29 |
| square-h2-weight-micro-1 (run 49465963618) | 16845496022 | 47e875e7e8dcaae1c822c55310ea4ae25d67679680dd1f5759961c2967cd7635 | 1 |

## Continuation
- The failed 23_23 source is SeedGroup6Part1_2Micro1.lean: layout : masksAgree label mask, not a failed weightRange arithmetic theorem. The original mask predicate has 1044 columns. Refine into 52 disjoint balanced leaves of at most 32 columns and join with the archived FinIntervals rules. The original theorem statement and previous module bytes are retained. Exact failed-source regression and Python syntax checks passed; the new Lean proof is not yet checked.
- Implementation pin: 46b4162a248a4814ed24cfdcfcbbad9c5575ccc0. It preserves all fifteen previously accepted unsplit seed groups for future endpoint integration.
- [Layout continuation](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49473260584).
- [14_21 checkpoint continuation and new cases 12_26, 13_27, 12_33, 13_30](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49473263497). New attempts reuse exact source, dependency and object hashes rather than treating archive existence as proof.
- Official [rectangular root PR #294544](https://github.com/lefttosolve2/open-math-agents/pull/294544) and [square R3 PR #296080](https://github.com/lefttosolve2/open-math-agents/pull/296080) both remain open and unmerged. No duplicate child submission.

Remaining accepted-case count target: 41. The original SquareAssembly/ReviewSquare endpoint still requires a final strict check after all 61 cases pass.
