# Square H2 recovery ledger — 2026-12-15 15:07 JST

Continuation of [14:41 ledger](square_recovery_20261215_1441JST.md). Scope: the original archived 61-case integration table, not official acceptance of the full square H2 theorem.

## Accepted-case union: 21 / 61
- The prior 20 accepted cases remain untouched.
- 14_21 is newly accepted: [run 49473263497, job 152298604696](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49473263497/job/152298604696). The theorem verified_14_21 is kernel accepted and axiom log lists propext, Classical.choice, Quot.sound.
- 12_26 and 23_23 timed out at the discretionary 720-second research budget (exit 124), with zero recorded failed modules. These are partial checkpoints, not accepted cases.
- 13_27 was in progress; 12_33 and 13_30 queued at the time of the snapshot.

| Run / artifact | ID | SHA256 ZIP | New checked | Largest process RSS (GiB) |
|---|---:|---|---:|---:|
| 49473263497 / square-h2-small-resume-14_21-1 | 16848118182 | ad8446fdd485b6d9bf1b59d752478b555021d2b2897f78cb8ab61a44bc6e79aa | 6 | 9.14 |
| 49473263497 / square-h2-small-resume-12_26-1 | 16850040667 | 2f6523634bf0d2630e63aa9ca4ec0b3315bcd3d94c10b747efa79b5729daa32f | 45 | 7.25 |
| 49473260584 / square-h2-layout-resume-1 | 16848174765 | 056e55005f0e7715083da61c5889b3e5213f51788cec4b8cb710793fd850b78b | 51 | 7.12 |

All 102 newly checked entries were independently matched to SHA256 source, object, Lean log, kernel log and any recorded axiom audit; return codes were 0 and receipt failures empty. Process RSS is not a cgroup peak, and research receipts do not establish the official 7 GB limit.

## Immutable continuation policy
- Do not rewrite or discard any accepted module or published PR. Reuse exact source and dependency/object hashes through receipts and original artifacts.
- 12_26 was generated at pin 34e545de118fe0181659acd2ab9d52558d177fba and uses its same split driver; 23_23 uses pin 46b4162a248a4814ed24cfdcfcbbad9c5575ccc0 and exactly the same layout/weight driver.
- Only the Actions orchestration changed: commit 2f73d66aa1da8d1f041fd68a7380692491a61baa resumes both partial closures in series with all necessary old archives. No Lean proof source was changed in this continuation.
- Submission optimization is separate: profile only submission units after their exact assembly, then use narrowly scoped reductions/connection changes if necessary. Avoid rebuilding or changing passes to chase research RSS. Goal for each official submission is ample margin relative to the official checking time and memory budget; no claim that the present research objects already satisfy that budget.
