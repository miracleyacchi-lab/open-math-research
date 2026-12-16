# Square H2 exact-resume audit — 2026-12-16 13:26 JST

Previous [12:10 ledger](square_recovery_20261216_1210JST.md), commit d1bd107be85140ed5ce87d06bd1664822ed4d162.

**52/61 retained cases kernel accepted (39/40 small, 13/21 high).** New full cases 12_146 and 13_83. All 11 downloaded artifact ZIP digests matched GitHub metadata; 570 fresh module records audited against successful Lean/kernel/axiom/resource log SHA256s, source and object SHA256s, and precise dependency object hashes. The original numerical 641 modules remain accepted separately. The official H2 endpoint is NOT yet kernel accepted.

| Case | Fresh | Reused | Closure verified | Remaining | Case accepted | Artifact | Fresh max RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 11_144 | 82 | 220 | 302/310 | 8 | false | [16960570213](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707584048/artifacts/16960570213) | 7.181 |
| 12_146 | 65 | 228 | 293/293 | 0 | true | [16959069969](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707584048/artifacts/16959069969) | 7.902 |
| 13_83 | 2 | 245 | 247/247 | 0 | true | [16957293699](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707584048/artifacts/16957293699) | 8.160 |
| 20_34 | 71 | 194 | 265/275 | 10 | false | [16957609396](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707580311/artifacts/16957609396) | 7.151 |
| 21_23 | 19 | 273 | 292/304 | 12 | false | [16958529646](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707562213/artifacts/16958529646) | 14.127 |
| 21_26 | 19 | 266 | 285/298 | 13 | false | [16959167713](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707575162/artifacts/16959167713) | 14.106 |
| 22_25 | 78 | 196 | 274/294 | 20 | false | [16958639398](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707578007/artifacts/16958639398) | 7.181 |
| 22_26 | 86 | 240 | 326/344 | 18 | false | [16959621623](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707565940/artifacts/16959621623) | 7.203 |
| 23_23 | 4 | 690 | 694/724 | 30 | false | [16958233588](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707568875/artifacts/16958233588) | 6.682 |
| 23_24 | 56 | 183 | 239/290 | 51 | false | [16960974402](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707578007/artifacts/16960974402) | 8.029 |
| 23_26 | 88 | 250 | 338/370 | 32 | false | [16960010910](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49707572030/artifacts/16960010910) | 7.300 |

ZIP SHA256:
- 11_144: `82685f394a3cf793a3fa9834b5f506741ffe9b5ba73b1cd8f241e4785d4eca88`
- 12_146: `1b1fd11840ff022feb69116e5cf16f92e2f7952e85f2e5f31951e31ff644b9bd`
- 13_83: `e1c23d678d79ac9f4c49436acb18f1e6df5da268c8b54094f5d09baf85bf482d`
- 20_34: `108ca0a126b92b6eba04baf79fb7392b74d022ab65f5129a5b424a4b299b3edd`
- 21_23: `569ce1f3379737c79f7bee88ed1585cffe198c5047a18f6f7c63c8d0a969cf69`
- 21_26: `ed9f24adfea77fe64518de70fd072d3ee96c177942f17d35a3d5c886571013c2`
- 22_25: `5b8b62af1d8482b7860a31fdcacb30dd3a9101422ebe015fd5c5a90b388915d6`
- 22_26: `0ffe9c636c188ef26607364186aae40d2506017629c3dec7200c362bc413c612`
- 23_23: `e65ca6b771369ac497245f8c6f9003ae9fcaf5fdbd4d1303dd1dfcda2a9c0c5a`
- 23_24: `22cb24ea35d27f2a6e8710408f3d7c40554e76be9c7345d778523d9ce843d2f3`
- 23_26: `be6c3a81d0f8b13cbf6bfc6bb71e21f781d912a49fbfe3c8831cc5fbc9f890c6`

## Recovery changes

- v4 launched correctly in all eight affected cases. Four new failures have exit -9 and explicit kernel-journal cgroup OOM: 20_34 SeedGroup15Part2_10 (35.856s); 21_23 SeedGroup1Part2_18 (30.647s); 22_26 SeedGroup13Part2_18 (36.118s); 23_23 SeedGroup6Part2_24OOMV44 (38.968s). No mathematical contradiction reported. Timeout without recorded Lean failure: 11_144, 21_26, 22_25, 23_24, 23_26.
- [v5 source-pinned adapter](https://github.com/miracleyacchi-lab/open-math-research/commit/0eaab45df266163c699df2dcccd6984fc181fe2e), SHA256 c478a9366713a7cd8472c63a7124af2a87c90840ce1f43a1706c9294ed694d0b. Only four confirmed failed blocks plus three immediately following never-verified singleton leaves in the same 23_23 residual block are changed; all other generated sources preserved. Exact source SHA256s, original theorem statements, contiguous row/column coverage and absence of targets from full accepted receipts/dependencies verified. Both levels of injected Python driver compiled in an exercised dry run. For 20_34 and 21_23 split to nine singleton rows each, adding 14 and 13 modules respectively. For 22_26 (7 rows) and 23_23 (4 rows), single row decisions are too heavy so split each z domain into at most 128 indices, original entry equality body and t quantifier, glue by original FinIntervals.close and row index equality. This adds 81 and 40 modules respectively. The new Lean proofs have NOT yet been checked. Actual FinIntervals source SHA256 4a0d0be9f5ba384b6f0ecb77727721e255cd0d0b546a18de5ed1e33ae0a32865 matched previously checked receipt; holds/join/close definitions inspected.
- Revised total closure sizes: 20_34 289 (265 preserved), 21_23 317 (292 preserved), 22_26 425 (326 preserved), 23_23 764 (694 preserved). Retain v4 and original source pins for pure timeouts.
- 9 GiB cgroup, 1500s window, 35-minute job cap unchanged. RSS not cgroup peak; official checker compatibility not established.

## Final endpoint preparation (source audit, not a Lean pass)
Pinned SquareAssembly.lean Git blob b368ee0783312ae8004a3e822b62a552b561c57a, SHA256 0c441cf931ef46c5b230b1e7f4c9f25c080ee94c1ed8fb66c4bbb6d00b463ddd; ReviewSquare.lean blob 442e7ec455c769be0e5c46434deb250ba52b5e81, SHA256 0b3cc8217b3b4574f2879272d92c124ab827620e0300ea8d3592a82a209b0fb8. Both downloaded from pinned candidate and exactly matched original --finish pins. The 61 ordered imports and all 61 compactCheck case references were statically cross-checked against pending61.csv SHA256 19d9be802170e0b3496a7195c639d0e5ab48f1796582a3b127239367048f5129. Final square_h2 uses square_from_compact all_cases; ReviewSquare directly instantiates OMA.solution at the official H2 statement and includes #oma_guard and axiom print. No endpoint edits. The --finish driver requires all case modules and exact dependency closure plus both endpoint modules, and the actual OMA guard success log; no final check claimed.

## Eight new workflows
- [isolated-21-23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718110474) — 3f955e1241ae5989750a2d3c46e70a8ae2992bb2; in_progress at observation.
- [oom-22-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718114997) — d2f21c9f5b805bafa70f6783185e1d0f350856ac; in_progress at observation.
- [weight-micro](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718121121) — 87bd64a8945f7405e4c89680ecd9dda7799f266b; in_progress at observation.
- [oom-23-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718125598) — 71494e879449bc333d26ad07d1642974d0bb3e93; in_progress at observation.
- [oom-21-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718130813) — 0eda7ae3a1038b5e0270a9870af7085cc1527793; in_progress at observation.
- [oom-frontier-pair](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718137438) — 4a774bbef1aed44d87e8a1ab57c0ef04a47f4fce; queued at observation.
- [oom-20-34](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718143949) — 997b8f2f85077663f0c042c0d35a405e20a85ef2; in_progress at observation.
- [last-frontier](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718149342) — 2da86a7e818a37b7842d8bc332d59fcf5ceda021; queued at observation.

All nine unfinished cases assigned; YAML/shell/argument tests passed. No new official PR or accepted source edits. 
