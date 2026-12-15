# Square H2 recovery — 2026-12-15 17:24 JST

Prior snapshot: [16:30 receipt ledger](square_recovery_20261215_1630JST.md). Exact split source pin `34e545de118fe0181659acd2ab9d52558d177fba`, micro pin `46b4162a248a4814ed24cfdcfcbbad9c5575ccc0`, formal-conjectures pin `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. No previously checked Lean source or certificate was changed.

New terminal case kernel acceptance: 15x26 (SeedGroup7) and 10x37 (SeedGroup31). Both axiom audits succeeded. Retained case union 27/61 (19/40 small, 8/21 high); separate from official final H2 endpoint. 12x34 running as last observed. Other six cases stopped with exit 124, zero recorded checker failures.

## Downloaded exact receipt and byte audit

Independently downloaded and hashed archives, verified source and olean bytes, successful Lean/kernel/available axiom-audit log and resource hashes, exact source-to-closure binding, full-versus-delta checked records, and dependency olean hash / source binding against each full receipt (checked plus reused). All 263 new checked modules passed this audit. Remaining counts below mean modules in that case's exact closure not present in full receipt's checked/reused union.

| Case | Run | Artifact | New checked | Closure left | ZIP SHA256 | Peak process RSS GiB |
|---|---:|---:|---:|---:|---|---:|
| 23_23 | 49488371024 | 16854977808 | 53 | 239 | bfee88374a5f2fd3548ee31fb1443396b607d8fe797226dd955f57a0dad4416a | 6.928 |
| 15_26 | 49488380660 | 16854149747 | 6 | 0 | 14d9e4909c599c17dc351a1466a5dc94ed747d72d4d792f80ca246ffe8ccc239 | 9.256 |
| 13_27 | 49484658384 | 16854167807 | 24 | 3 | a0a9286f9c60f936c6fa48c788c3cd3d890795bac31480560ee344c6bd5857e9 | 7.249 |
| 20_20 | 49484658384 | 16855581931 | 35 | 34 | d4e77a7b092bffa5617e5bc29b093b4d2ff0cfc0d1680d39adc14e1884586134 | 10.291 |
| 19_23 | 49484658384 | 16857800072 | 41 | 23 | b3da4f54eeeb6de7ebc08873376554a43f6a8e807e3a99e49f3aa76a4538ffc7 | 10.426 |
| 21_23 | 49488528047 | 16854913733 | 33 | 43 | f03f1667f623d890b46e3037520938ea6071b778307843d7c76a9e6fa6156ec0 | 6.935 |
| 10_37 | 49488528047 | 16857248999 | 43 | 0 | 7f3d231040cb2157100cb4812a408f0524e1d02719c99b011017fc05dbfc4747 | 7.040 |
| 18_26 | 49488528047 | 16855554682 | 28 | 38 | a94b12b754319f744cb08e4b456b39958fd3b354a3d92e1083306733f79fae71 | 6.880 |

In particular, 23x23 has 407/646 closure modules; 13x27 has 165/168. GNU time RSS measurements are not the scope's charged-memory peak (shared mappings can make them differ); the research driver requests 9G per heavy phase, but reported process RSS can exceed it. This is not proof of compliance with official memory constraints.

## Scheduled continuation (not acceptance)

- [23x23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496780524), started, workflow-only commit `88ae6a078566336745b6d41368c2f2690a442444`: add exact 53-module checkpoint to all prior compatible archives.
- [13x27, 19x23, 20x20](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496786307), queued as observed, workflow-only commit `5180da13bfcf96c5db4341f8a81d761ad9e6afcf`: prior source pin and closure order retained, add exact latest target deltas; no completed cases in matrix.
- [18x26, 21x23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496798624), queued as observed, workflow-only commit `882bfb3d911cd02f872f82834f588834680c3517`: same base artifacts in same order, add target's latest delta.
- [12x34 original frontier](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49488528047) remains active; no duplicate.
- Three new runs use 900-second outer budget, 25-minute job cap, serial matrices, upload fresh delta regardless of timeout. YAML and embedded bash syntax checked before commits. Total 27 accepted, 7 assigned, 27 unassigned.

## Official submission observation

PR #294544 and #296080 both OPEN; no comments, no commit combined statuses. PR-triggered workflows for submitted heads reported startup_failure and zero jobs: [rectangular PR run](https://github.com/lefttosolve2/open-math-agents/actions/runs/49332671183), [square batch PR run](https://github.com/lefttosolve2/open-math-agents/actions/runs/49448099143). This is not a Lean rejection, and does not establish whether the separate scheduled pipeline checked either PR; no official verdict observed. Current main's [.github/workflows/batch-check.yml](https://github.com/lefttosolve2/open-math-agents/blob/main/.github/workflows/batch-check.yml) and [.github/workflows/batch-pr.yml](https://github.com/lefttosolve2/open-math-agents/blob/main/.github/workflows/batch-pr.yml) show CHECK_MEM=6G and separate scheduled checks (including batch title route); [tools/batch_check.sh](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/batch_check.sh) default single retry 13G where cap available; [tools/batch_pr.sh](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/batch_pr.sh) default batch alone-retry budget 1800s shared across phases; [tools/check.sh](https://github.com/lefttosolve2/open-math-agents/blob/main/tools/check.sh) uses 1800-second Lean timeout. Actual server configuration, availability and verdict not inferred from defaults. Do not duplicate or split the already open PRs until an actual verdict or dependency merge warrants it. No PC commands issued.
