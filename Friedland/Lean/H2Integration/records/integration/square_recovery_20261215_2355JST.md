# Square H2 — audited exact-resume ledger (2026-12-15 23:55 JST)

Prior [22:20 checkpoint ledger](square_recovery_20261215_2220JST.md).

**30/61 retained cases kernel accepted (22/40 small, 8/21 high); 9 partial, 22 untouched.** Newly accepted: 12_34 and 13_33. 641 numeric proof modules had passed earlier. The final original H2 endpoint is not yet checked. Official LTS acceptance is separate.

Downloaded all 11 delta ZIPs; verified each archive digest against the GitHub Actions SHA256. Recomputed 246 fresh source/object/log/audit/resource hashes and verified exact imported object dependencies against the full receipts. No accepted Lean source edited. Confirmed eight outer exit 124 timeouts from job logs; the ninth unsuccessful job had Lean exit -9, outer exit 1.

| Case | Fresh | Reused | Accepted closure | Remaining | Kernel accepted | Artifact | Max fresh RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 12_34 | 2 | 186 | 188/188 | 0 | True | [16884486332](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549396770/artifacts/16884486332) | 6.716 |
| 13_33 | 48 | 142 | 190/190 | 0 | True | [16891801204](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083/artifacts/16891801204) | 8.615 |
| 18_26 | 6 | 200 | 206/211 | 5 | False | [16884579284](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549396770/artifacts/16884579284) | 10.952 |
| 18_28 | 35 | 144 | 179/207 | 28 | False | [16890405559](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083/artifacts/16890405559) | 9.976 |
| 19_23 | 3 | 202 | 205/209 | 4 | False | [16884184165](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549400077/artifacts/16884184165) | 12.538 |
| 20_20 | 4 | 209 | 213/222 | 9 | False | [16885918190](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549400077/artifacts/16885918190) | 11.651 |
| 21_23 | 0 | 191 | 191/219 | 28 | False | [16886260254](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549396770/artifacts/16886260254) | 0.000 |
| 21_26 | 39 | 143 | 182/216 | 34 | False | [16892019377](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083/artifacts/16892019377) | 13.594 |
| 22_25 | 32 | 143 | 175/230 | 55 | False | [16888140958](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083/artifacts/16888140958) | 7.054 |
| 23_23 | 46 | 463 | 509/646 | 137 | False | [16883789147](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549405701/artifacts/16883789147) | 6.967 |
| 23_24 | 31 | 143 | 174/246 | 72 | False | [16884623095](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49549412083/artifacts/16884623095) | 7.009 |

Archive SHA256:

- 12_34: `a7627ef7389385ebf051e0826b7d4d786b9f31140ff83298ab7f98f56a1ced00`
- 13_33: `76eaec2c199c2f4da6acfca7a93f0b3fc228e3661325dbe361e9f4c29b0c3111`
- 18_26: `8cf19889eb78b1f1d825bf050952bd7ea9d71782e607f5dda6163583d9baf078`
- 18_28: `104246070aebebb405e8b6747b1833017e1725aaf09b13b5af70386a52ed9671`
- 19_23: `0b09957b7e26ad5020bf63bcbd457baf0c38d48867a796da927c65fef59fd0aa`
- 20_20: `8105c6334a4a28c0a23be9416ac739fcde2255d2d391bf3c9c0ae1f2e6a9072e`
- 21_23: `f77de8a3305fd09d5d542eac18db44c1269419d3931a177c9bf2f122f31cc4c4`
- 21_26: `b7f14b07645eb9384596a57dc0d74ca119824ed3ffb2003a57f052b95e87d144`
- 22_25: `093646bd099c5b49a95a308c989f517f1a5b5a790195e256a98588d00bba299d`
- 23_23: `e76f93470e0dfefbfebee021c54e633cec468ee2a6cd2fe64371bd6375e4d5e6`
- 23_24: `a9572d9f7a1c0a8d21de4bcf82ab3fd41cc7e264fa4b190052a2a34b1420e23b`

## Isolated 21_23 recovery

- Repeated failure at exactly `SeedGroup1Part2_2` (Lean -9, 51.075s; failed source SHA256 f6bae73f660adfcd011401b356da2d9911382411791082d66c8b82871d4fa845). Empty Lean and resource logs again; no observed OOM counter, so memory cause not asserted. 191 verified exact objects reused, zero newly accepted.
- Rechecked the previously staged 8-declaration isolation against the actual repeated failure bytes. No accepted module depends on the unaccepted module; seven new module names do not collide with the old closure. Every original proof declaration body preserved, every other module preserved; original final module name retained. Static tests passed; not yet Lean accepted.
- Activated the [pinned isolation adapter](https://github.com/miracleyacchi-lab/open-math-research/commit/58040d4bfb1089fd5ebb57015639432986c643fc). Compared source pins: recover_seed_batch, split_seed_modules, archive_seed_delta, split_recovery_driver identical; no Lean source changes. Added best-effort filtered kernel OOM diagnostics to this isolated job. Any positive OOM finding requires inspecting the actual returned diagnostic. Expected closure grows by seven modules, 219 to 226; the previous 191 remain reusable.

## New workflows

Same 9 GiB per-phase memory scope; research outer deadline raised from 900s to 1500s and job timeout from 25 to 35 minutes to avoid repeated setup costs while retaining an archive-upload margin. Official checker limits unchanged. Each matrix max-parallel 1, no accepted case requeued. YAML/bash syntax and simulated exact argument count/receipt paths passed for all 14 matrix entries.

- [21_23 isolated](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568830821) — workflow commit d1b1acb5e8ab4f3ba8cbeac44dc84470353f2c52.
- [19_23, 20_20](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568835266) — workflow commit 8d4adb219269ab59ca73d8fc36651dd65be798a5.
- [18_26, 18_28, 21_26, 22_25, 23_24](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603) — workflow commit 19a810c13f601ebe9ba2c48fb16a515241933f1e.
- [23_23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568849953) — workflow commit d6efd0b4dc280e7d8f808005b0648bb9e3882756.
- [22_26, 9_41, 23_26, 13_36, 17_35 (five smallest remaining ambient dimensions, 14872, 15129, 15548, 16848, 20825)](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209) — workflow commit f35fbc22fe04f5d5a28accef50f5ce91b99e631d.

All five runs observed with jobs in progress or queued. 14 cases assigned (9 partial + 5 new), 17 still unassigned. No new completed case from these workflows is claimed yet.
