# Square H2 frontier — 2026-12-15 (15:10 JST snapshot)

The table is the exact case index from [pending61.csv at pinned source](https://github.com/miracleyacchi-lab/open-math-research/blob/3d1f3201d63d6617da148eeba346c819edcb632f/Friedland/Lean/H2Integration/finite/pending61.csv), cross-referenced with the existing Square61 smallMap/highMap partition. It tracks archived unresolved witnesses, not complete official R3.H3/R3.H4 acceptance. The original 21 accepted cases and their proof sources are untouched. Prior [15:07 receipt ledger](square_recovery_20261215_1507JST.md).

- Small-axis group (a=8..13): 15 accepted / 40 retained; high-axis group (a>=14): 6 accepted / 21 retained. These counts exclude the general anchor coverage already encoded in the existing research bridge; do not equate a completed retained-case group with a merged official PR.
- New high case order: 20_20, 14_26, 19_23, 15_26. They are the four smallest unassigned ambient dimensions; dimension is a heuristic, not a prediction of memory or runtime. [New workflow](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49477062949) has max-parallel 1 and the same original split source pin 34e545de118fe0181659acd2ab9d52558d177fba. No repeat of already accepted cases.
- [Prior checkpoint continuation](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49476699746) and [prior queue](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49473263497) remain active. The new queue does not overlap either.
- Accepted = 21; previous queued/in progress = 5; new queued = 4; unassigned = 31. Each unfinished case must still pass the original strict Lean kernel checks. Official submission resource profiling remains separate.

| index | case | group | ambient dimension | status |
|---:|---|---|---:|---|
| 0 | 23_26 | high | 15548 | unassigned |
| 1 | 21_23 | high | 11109 | unassigned |
| 2 | 23_24 | high | 13248 | unassigned |
| 3 | 21_26 | high | 14196 | unassigned |
| 4 | 22_25 | high | 13750 | unassigned |
| 5 | 18_26 | high | 12168 | unassigned |
| 6 | 23_23 | high | 12167 | previous active/queued |
| 7 | 15_26 | high | 10140 | new queued |
| 8 | 20_21 | high | 8820 | kernel accepted |
| 9 | 18_21 | high | 7938 | kernel accepted |
| 10 | 18_28 | high | 14112 | unassigned |
| 11 | 17_35 | high | 20825 | unassigned |
| 12 | 19_23 | high | 10051 | new queued |
| 13 | 22_26 | high | 14872 | unassigned |
| 14 | 20_20 | high | 8000 | new queued |
| 15 | 20_34 | high | 23120 | unassigned |
| 16 | 14_22 | high | 6776 | kernel accepted |
| 17 | 12_71 | small | 60492 | unassigned |
| 18 | 12_45 | small | 24300 | unassigned |
| 19 | 12_46 | small | 25392 | unassigned |
| 20 | 14_21 | high | 6174 | kernel accepted |
| 21 | 14_23 | high | 7406 | kernel accepted |
| 22 | 12_70 | small | 58800 | unassigned |
| 23 | 14_26 | high | 9464 | new queued |
| 24 | 12_33 | small | 13068 | previous active/queued |
| 25 | 10_76 | small | 57760 | kernel accepted |
| 26 | 12_25 | small | 7500 | kernel accepted |
| 27 | 12_26 | small | 8112 | previous active/queued |
| 28 | 16_20 | high | 6400 | kernel accepted |
| 29 | 10_36 | small | 12960 | kernel accepted |
| 30 | 10_77 | small | 59290 | unassigned |
| 31 | 10_37 | small | 13690 | unassigned |
| 32 | 12_146 | small | 255792 | unassigned |
| 33 | 10_24 | small | 5760 | kernel accepted |
| 34 | 12_34 | small | 13872 | unassigned |
| 35 | 12_145 | small | 252300 | unassigned |
| 36 | 8_34 | small | 9248 | kernel accepted |
| 37 | 8_33 | small | 8712 | kernel accepted |
| 38 | 9_41 | small | 15129 | unassigned |
| 39 | 11_23 | small | 5819 | kernel accepted |
| 40 | 11_31 | small | 10571 | kernel accepted |
| 41 | 11_60 | small | 39600 | unassigned |
| 42 | 11_144 | small | 228096 | unassigned |
| 43 | 13_24 | small | 7488 | kernel accepted |
| 44 | 13_30 | small | 11700 | previous active/queued |
| 45 | 13_36 | small | 16848 | unassigned |
| 46 | 13_48 | small | 29952 | unassigned |
| 47 | 13_83 | small | 89557 | unassigned |
| 48 | 13_153 | small | 304317 | kernel accepted |
| 49 | 9_28 | small | 7056 | kernel accepted |
| 50 | 9_70 | small | 44100 | unassigned |
| 51 | 11_26 | small | 7436 | kernel accepted |
| 52 | 11_45 | small | 22275 | unassigned |
| 53 | 11_85 | small | 79475 | unassigned |
| 54 | 13_23 | small | 6877 | kernel accepted |
| 55 | 13_27 | small | 9477 | previous active/queued |
| 56 | 13_33 | small | 14157 | unassigned |
| 57 | 13_41 | small | 21853 | unassigned |
| 58 | 13_66 | small | 56628 | unassigned |
| 59 | 13_108 | small | 151632 | kernel accepted |
| 60 | 13_258 | small | 865332 | kernel accepted |
