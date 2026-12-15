# Square H2 audited exact-resume ledger — 2026-12-15 22:20 JST

Previous frontier: [15:10 ledger](square_frontier_20261215_1510JST.md). Previous audited snapshot: [17:24 commit](https://github.com/miracleyacchi-lab/open-math-research/commit/3e739f582f850396e76e50616f8f99839452f9b4).

**Retained-case union: 28/61 kernel accepted (20/40 small, 8/21 high).** The 641 numerical proof modules were previously validated. Six incomplete case closures are being resumed; 27 untouched cases remain, five of them newly assigned. These are research results, not official Left to Solve acceptance. No already accepted Lean source was edited.

All seven recent delta ZIPs were downloaded and their SHA256 matched the Actions artifact digest. Independently checked the 182 fresh records against source hashes, object hashes, successful Lean/kernel/axiom log hashes, resource-receipt hashes, and exact imported object dependencies from the full receipt. 13_27 is newly kernel accepted. Five other runs hit the outer 900-second timeout; the 21_23 failure was separately audited and excluded from success counts.

| Case | Fresh | Reused | Accepted closure | Remaining | Case kernel accepted | Artifact/run | Fresh max RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 12_34 | 44 | 142 | 186/188 | 2 | False | [16858602313](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49488528047/artifacts/16858602313) | 7.575 |
| 13_27 | 3 | 165 | 168/168 | 0 | True | [16858710586](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496786307/artifacts/16858710586) | 7.983 |
| 18_26 | 27 | 173 | 200/211 | 11 | False | [16859413086](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496798624/artifacts/16859413086) | 12.415 |
| 19_23 | 16 | 186 | 202/209 | 7 | False | [16859094367](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496786307/artifacts/16859094367) | 13.274 |
| 20_20 | 21 | 188 | 209/222 | 13 | False | [16861441579](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496786307/artifacts/16861441579) | 13.503 |
| 21_23 | 15 | 176 | 191/219 | 28 | False | [16860411479](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496798624/artifacts/16860411479) | 13.239 |
| 23_23 | 56 | 407 | 463/646 | 183 | False | [16858627893](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49496780524/artifacts/16858627893) | 6.949 |

Archive SHA256 (in case order):

- 12_34: `55bbeb96c78aa02808834645079bde46273a09a21dafc4767fb2f47c5e3d615e`
- 13_27: `f0c45e6b0813dc5bdd69f01f0b0f6dcf948f0b661f931cbe4cec6c3ec6e71959`
- 18_26: `0cb158d4533dd4689d85631b4c2c7a1f9f65659401783ef7a1d5fea1077b9d1c`
- 19_23: `f3ebcc55e142afcb677f422cf2fb698c2b7c56eceb5096204d38d595fb72accc`
- 20_20: `56db0dd536bef99048bcd8fb9e8958309177ab87c680788c1fb83928008b68d4`
- 21_23: `2dceb1d41837e1dcae92d5c2bc60d7fc147e0c6267bb0943eafd5fc95893f000`
- 23_23: `44fd4b4fdf7b08ca6bd33eb5198c717a78b99b6497bdf58d2336b98390fc9d35`

## 21_23 failure diagnosis

- `SeedGroup1Part2_2`: Lean exit -9 at 26.116s. The log and resource file were both empty; there is no measured failure RSS, no cgroup OOM counter, and no proof error diagnostic. Do not classify this as a proved OOM or mathematical error.
- Confirmed no accepted/reused module directly imports the failed module. The 27 blocked downstream modules were not counted as passed. All 191 accepted objects remain eligible for exact reuse.
- Retry the original source with the same 9 GiB cgroup policy, not a blanket memory-limit increase. GNU time max RSS is not the cgroup peak; mapped/shared pages may differ. The recorded 13.503 GiB max RSS is not evidence of official checker compatibility.
- Staged an inactive, locally static-tested [declaration isolation adapter](https://github.com/miracleyacchi-lab/open-math-research/commit/58040d4bfb1089fd5ebb57015639432986c643fc). It pins the failed source SHA, preserves all eight original declaration bodies and other modules, gives each declaration its own import boundary, and retains the original last module name. Source layout, Python compile, anchor injection, declaration conservation, collision and changed-pin rejection were tested. Lean has NOT checked this fallback. It is not scheduled and should only be activated if the original retry fails and after auditing the retry receipt.

## Next exact workflows

Each matrix has max-parallel 1 and the same original source/driver pin. The outer timeout and per-phase memory limit are unchanged. Archive upload is unconditional. No completed case is requeued.

- [12_34, 18_26, 21_23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549396770) — pinned source 34e545de118fe0181659acd2ab9d52558d177fba; workflow commit 224173f736b542b0d0ad79214ea951cf4d1b779c.
- [19_23, 20_20](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549400077) — same source; workflow commit 1e31262c3a87e7367cbf44d2bcc7a92836cb5b07.
- [23_23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549405701) — pinned micro source 46b4162a248a4814ed24cfdcfcbbad9c5575ccc0; workflow commit f9a45fc3c88c3534a146ff03a73ddb188b653635.
- [23_24, 22_25, 18_28, 13_33, 21_26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083) — five smallest unassigned ambient dimensions (13248, 13750, 14112, 14157, 14196); same original split source; workflow commit d18e05046a9d78eea97527deead7a24883ddba17.

All four push-triggered runs and eleven jobs were observed in progress/queued. YAML parser, bash syntax, exact prior workflow comparison passed before publication. The new case closure checks are not yet complete. 22 further cases are not assigned at this snapshot.
