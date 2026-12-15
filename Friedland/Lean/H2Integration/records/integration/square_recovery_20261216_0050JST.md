# Square H2 — audited exact-resume ledger (2026-12-16 00:50 JST)

Prior [23:55 checkpoint ledger](square_recovery_20261215_2355JST.md).

**33/61 retained cases kernel accepted (23/40 small, 10/21 high); 8 partial, 20 without any completed fresh-case receipt.** Newly accepted 18_26, 19_23, 9_41. 641 numeric proof modules previously validated. Final original H2 endpoint remains unchecked. Official acceptance separate.

Downloaded all 8 available completed delta ZIPs; every SHA256 matched the GitHub Actions digest. Independently audited all 211 fresh module receipts, original source and object bytes, successful Lean/kernel/axiom logs, resource logs, exact dependency object hashes. Confirmed three outer exit 124 timeouts and two -9 Lean terminations (outer exit 1). Older matrix jobs still running/queued were not treated as completed.

| Case | Fresh | Reused | Verified closure | Remaining | Case kernel accepted | Artifact | Max fresh RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 18_26 | 5 | 206 | 211/211 | 0 | True | [16894078649](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603/artifacts/16894078649) | 11.375 |
| 18_28 | 23 | 179 | 202/207 | 5 | False | [16897473274](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603/artifacts/16897473274) | 13.085 |
| 19_23 | 4 | 205 | 209/209 | 0 | True | [16893554365](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568835266/artifacts/16893554365) | 13.426 |
| 20_20 | 5 | 213 | 218/222 | 4 | False | [16899096852](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568835266/artifacts/16899096852) | 13.319 |
| 21_23 | 0 | 191 | 191/226 | 35 | False | [16894788093](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568830821/artifacts/16894788093) | 0.000 |
| 22_26 | 34 | 146 | 180/234 | 54 | False | [16894208599](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209/artifacts/16894208599) | 8.145 |
| 23_23 | 86 | 509 | 595/646 | 51 | False | [16896592839](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568849953/artifacts/16896592839) | 7.003 |
| 9_41 | 54 | 137 | 191/191 | 0 | True | [16896484569](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209/artifacts/16896484569) | 6.961 |

Archive SHA256:

- 18_26: `0cfc0b9ecbcf4759c814ea456f057cfeeba11fb775b554a789cd3bc6df3535b4`
- 18_28: `d0cd254bdfd2389fdbba2d4a70f56350be9fce6d2478cb3904fab8e39c1e6fa4`
- 19_23: `a5dfd7236504472bd3ed789ad19cf42cacae5ceb7437f61d7c8a3abc24aac761`
- 20_20: `a0775fc36fc399c64a8ed71e9866a627dbeb73a332bc060b03d92af37656a56f`
- 21_23: `642359f0dbaf977b44e7469938abed37a4c99693d58ce35b70ca6ae71306cd8b`
- 22_26: `bfd88dfa91745990926467779b277e5c0e606d75474d4a043a6277bd85e9b6b8`
- 23_23: `922040bf7eab4cc5ee9fc713d1ce234c54fd0fc104d6d07a5b9f99b95a915fd2`
- 9_41: `bf70c4cac5447d417d908fac81f99c98a2f2cd9d7a56c29a6eb225bb1cd4e1de`

## Confirmed OOM and targeted refinement

- 21_23 isolation pinpointed `SeedGroup1Part2_2Isolated0` containing only theorem labels: equality of the entire Fin 930 label functions. Lean exit -9 at 35.75 s; the filtered Linux kernel journal at 14:59:59 UTC reports CONSTRAINT_MEMCG and Memory cgroup out of memory: Killed process (lean), with anon-rss 9214240 kB and file-rss 4405432 kB. OOM is confirmed for this isolated run; no mathematical error was reported.
- Journal SHA256: `81e0781745d4e18d1aeb59a3876d5fda12381b322bf470fe45ded21c61837c87`. Failed isolated source SHA256 a4e2c84a4364073de1d2f322be3e903ac692efc3f4a567601afad26f3891054e. Previous 191 exact accepted objects reused; no accepted module imports failed target.
- 22_26: `SeedGroup13Part1_2` exit -9 at 40.582s; source SHA256 153fe69947d903b4776e673d65801d661de50b3e96f62063bfae30db98ec0bc2. Contains layout theorem and 16-row weight interval. Memory pressure suspected, not independently confirmed because no cgroup diagnostic collected previously. 180 verified objects retained; no accepted module depends on target.
- [New source-pinned adapter](https://github.com/miracleyacchi-lab/open-math-research/commit/ae795614d21451758fb179163d10cffad48a2add) modifies only the two never-accepted modules. For 21_23, use FinIntervals.holds/join/close for the unchanged equality pointwise on disjoint intervals of at most 16 indices, then funext. For 22_26, verify original digit-mask predicate on intervals of at most 32 rows, and first 16-row weight range on blocks of 4. Each leaf uses kernel decide. Retains original theorem statements, names, all prior accepted sources; no change to existing Lean proof files. Domain partition, no-name-collision, exact failed SHA, original statement preservation, Python compile and adapter-anchor injection tested locally. Actual Lean acceptance is pending.
- New closure sizes expected 286 (21_23, +60) and 274 (22_26, +40); verified counts unchanged until fresh Lean passes. Both new jobs use original 9 GiB memory policy and best-effort OOM journal capture. 25min research run window and 35min job timeout remain; official checker compatibility is not implied.

## Verification continued

- [20_20 final four](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581045053) — commit 1a80d04481771947a0e6f5200ec4b8ab45121c2a.
- [18_28 final five](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581050600) — commit ec9ffb0e72d42ababc016d0c7672e1ddedf9c537.
- [23_23 last 51](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581060482) — commit 7fac81933c9071ea717bc497c6a0a653521482a6.
- [21_23 interval OOM recovery](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581066006) — commit 1c0e67b7692197bef66a5987f50356e5d7abb640.
- [22_26 interval recovery](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581072478) — commit 1836a415dd1397496712c9efadb7f2083de74d85.
- [13_41, 11_45, 20_34, 12_45, 12_46 (next five smallest unassigned ambient sizes)](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581080725) — commit 171fe85bc7596d7c149ecbb1aaae1ae2d67b233d.

All six new runs observed in progress or queued; validated YAML/bash and simulated archive arguments for all ten new matrix entries. Earlier [frontier](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603) continues 21_26,22_25,23_24; earlier [new frontier](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209) continues 23_26,13_36,17_35. No overlap with ten new jobs. 16 assigned outstanding, 12 still unassigned. Do not mark new run results accepted before fresh receipt audit.
