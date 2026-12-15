# Square H2 recovery — 2026-12-15 16:30 JST

Prior snapshot: [16:04 receipt ledger](square_recovery_20261215_1604JST.md). Exact proof sources remain immutable: split `34e545de118fe0181659acd2ab9d52558d177fba`, 23x23 micro `46b4162a248a4814ed24cfdcfcbbad9c5575ccc0`; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

New strict case acceptance: 12x33 (SeedGroup24), 13x30 (SeedGroup44), bringing retained case total to 25/61 (18/40 small, 7/21 high). This is not full original H2 endpoint acceptance. 23x23 and 15x26 exhausted outer time limit (exit 124, no checker failure). 13x27 running, 20x20 and 19x23 queued in run 49484658384.

## Audit
Downloaded each new delta. Validated archive SHA256, exact source-to-closure binding, olean, successful Lean/kernel/available axiom-audit logs, resource files, and every fresh module's dependency olean hash and dependency source binding against full receipt (checked + reused records). Verified `checked` equality between delta and full receipt. 104 freshly checked modules; no recorded checker failures.

| Case | Run | Artifact | New kernel checked | Status | ZIP SHA256 | Peak process RSS GiB |
|---|---:|---:|---:|---|---|---:|
| 23_23 | 49484646000 | 16852973786 | 64 | checkpoint | 3cd96d96fae66932daffa8828bc4baa5b85ebdb064de1761bc4c3dc8689d7673 | 6.908 |
| 13_30 | 49484658384 | 16853911361 | 11 | accepted | 2e2990b4c41bf6bcdfdb3807afcdfa97ceef679456deb9634fe091ac5c0c2e6e | 7.950 |
| 12_33 | 49484658384 | 16853900412 | 1 | accepted | b4119ca9d3f9ff6bae4eebc84a71f0682d956018eba766d180bd93187c2fdb77 | 6.654 |
| 15_26 | 49477062949 | 16852996819 | 28 | checkpoint | 07338b05c49e620a640ddffb9451ac77fa0c92a521ab29c423eaea9524fc211b | 7.860 |

Both newly accepted terminal modules passed their axiom audit. 13x30 and 15x26 had >7 GiB measured process peaks in upstream submodules; 23x23 new delta and 12x33 final module each had measured process peak <7 GiB, which does not establish total cgroup peak or official combined proof acceptance. Preserve all verified sources/objects.

## Scheduled work (not yet acceptance)
- [23x23 continuation](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49488371024), in progress; commit `6299c86fa6da7ee4994991309ddc80956c5b171d`. Reuses previous common, pilot, group5, micro, layout, 48-module and 64-module deltas.
- [15x26 continuation](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49488380660), in progress; commit `7150b86e0840be4e47fff684b0c4a8c90f66403c`. Reuses exact 28-module delta plus original closures.
- [Existing partial queue](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49484658384): 13x27 running; 20x20 and 19x23 queued; 12x33 and 13x30 complete.
- [New untouched queue](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49488528047), queued; commit `1d8004c41a0f32f313cfa51ba522b0531b4160b7`. Cases chosen by ascending ambient dimension among the prior unassigned set: 21x23 (11109), 18x26 (12168), 10x37 (13690), 12x34 (13872). Base exact artifacts plus recent available audited closure deltas on matching split source pin; cached candidates only accepted when source and dependency olean hashes agree. All matrices serial, 900-second outer budget, 25-minute job cap, retain delta even after timeout. YAML and embedded shell syntax checked before commit.

After assignment: 25 accepted + 9 running/queued + 27 previously unassigned remaining = 61. No Lean proof or certificate edits. Research workflow scheduling only.

## Official PRs
Both #294544 and #296080 reported OPEN through GitHub issue metadata during this turn. No child PR or resubmission initiated. No PC command needed now.
