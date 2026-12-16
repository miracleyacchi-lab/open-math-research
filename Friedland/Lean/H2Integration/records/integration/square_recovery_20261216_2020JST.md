# Square H2 — 2026-12-16 20:20 JST verification delta (20:26 JST continuation)

56/61 residual cases complete in research environment; no official endpoint acceptance. Three new complete cases: 20_34, 21_23, 21_26. Exact source/object/log/dependency/axiom receipts audited. New successful modules 4366, cumulative frontier source pins 8608 (all match the 15599-module full source preflight closure). No explicit failure record in the other five; they reached 10800-second deadline. No accepted proof sources changed.

| case | new checks | accepted/current closure | terminal |
|---|---:|---:|---|
| 20_34 | 456 | 1036/1036 | accepted |
| 21_23 | 487 | 1004/1004 | accepted |
| 21_26 | 549 | 1210/1210 | accepted |
| 22_25 | 776 | 1337/1664 | timeout |
| 22_26 | 653 | 1399/1794 | timeout |
| 23_23 | 505 | 1498/2481 | timeout |
| 23_24 | 458 | 959/2213 | timeout |
| 23_26 | 482 | 1147/2124 | timeout |

Remaining per-case module occurrences: 3936 (not distinct proof obligations or mathematical percentage).

## Verified artifact data
- 20_34: [run 49750280040](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750280040), artifact 16987209672, sha256:79cecd97833b176124341dd350e824e36317d4c7806c585d24600cea87a2ac59
- 21_26: [run 49750284383](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750284383), artifact 16992425366, sha256:2229c6414345045a2251747930165e6cf421b0ed167c93547633d76587526656
- 22_26: [run 49750287090](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750287090), artifact 16992172111, sha256:89eb291cd14d04483282edcb941adc7e9b98f265cfef33ddecf00daa1997fb72
- 23_26: [run 49750289859](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750289859), artifact 16993066749, sha256:23a784ecefbc805863f532165816a83fdef3034856b25700e13da4f6dc0870da
- 22_25: [run 49750295384](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750295384), artifact 16990958118, sha256:6125b3410ba32e670edbbb4f05d572610ed19ca9bc4a402a2df2e688a20b1f6c
- 23_23: [run 49750299826](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750299826), artifact 16992506959, sha256:52de475ce255f3b05f8db84d34921bca37d3b7067f103f3ae3499ee94d481a47
- 21_23: [run 49750303546](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750303546), artifact 16992130351, sha256:a675f55e0a41b879b455b40cea18860c2d70b17b08bf46a74c6667dbc42b50dd
- 23_24: [run 49750308214](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750308214), artifact 16992336320, sha256:938f17ef657ef95b41109840d258d7b6dbaa81e9c176be382efadd2f4f4c55ef

## Exact continuations
Do not restart the three terminal-success jobs. Five remaining case runs reuse the latest archived receipts. Two have 10800-second windows; three heavier cases 16200-second windows. Same V7/V9 pinned generator, no proof modifications, 9 GiB research cap and independent checker remain.
- oom-22-26: [run 49784821638](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49784821638) (in_progress); d2e2d2f9d6a9e8cd4dd033b2634aad92594112aa
- oom-23-26: [run 49784824422](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49784824422) (in_progress); 505c1a93b23c2fcbaea19b3d3cb30bfc9a30373c
- oom-frontier-pair: [run 49784830295](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49784830295) (in_progress); 4ed923e5fa199502f484ca231050214ffb24ce18
- weight-micro: [run 49784832533](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49784832533) (in_progress); a4cfdbbd6f7c0a2120bda24e169ff9e6c73eb7dd
- oom-23-24: [run 49784836546](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49784836546) (in_progress); e64ed3fc502dca6ab5273dcd4f56f60b1528b2a0

## Exact final integration preparation
- 150 candidate artifacts listed in square_checkpoint_inventory_20261216_2020JST.json, commit 70eebe7a867fabfbbc63730248e7942e2cdc443b; checked-frontier source pins commit 92ba968c5930af567a15bc7d6c0b7566c49682d4.
- All six baseline numerical shard ZIPs and two baseline proof ZIPs re-downloaded, exact SHA matched. One baseline download timed out locally. Local partial replay audit: 78/150 archives, 8736 modules with matching source/receipt files, 366 dependency-hash-closed modules; NOT_READY because prior archives and unfinished modules remain. No kernel verdict implied by this offline audit.
- New read-only-with-respect-to-proofs GitHub Actions pre-integration audit retrieves 150 archives plus source-preflight ZIP by immutable artifact IDs at bounded parallelism, verifies SHA256, checks dependency closure without Lean recompilation. [Run 49785586432](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49785586432) observed in_progress. YAML, shell, embedded Python syntax and pinned input blobs validated; live download/audit results pending. Does not claim complete integration readiness.
- Upstream PRs #294544, #296080, #227367 open/unmerged, no upstream mutation.

## Separate H3 workstream
Wave28 at 19:44 JST: checked smallLower, smallUpper34 and smallUpper35 exact manuscript fields total 129798 disjoint formats (not all H3). Ten-row short list five, twelve-row short list eight. Whole official H3 not proved in Lean. See commit 9fb23cb8b43933c3f41e0ee6bb670a0c16c65b5d and 0b933a226de651d2ee360b35bc2bdd4f87cea6b5; latest four-row family checkpoint a778c27c4553ab48fdffa4d46e5635c7ff531ea8. Their verification records inspected, not rerun here.
