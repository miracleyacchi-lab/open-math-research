# Square H2 recovery audit — 2026-12-16 14:07 JST

Scope: the 61 residual square-H2 dimension cases, not the official endpoint or upstream acceptance. The previous 52 accepted cases are retained. All nine new artifact ZIPs matched the GitHub-reported SHA256, and their receipts, source/dependency pins and strict check logs passed audit (`audit_1403.py`). 76 fresh module checks; (11,144) now accepted. Total 53/61: small 40/40, high 13/21. Previously accepted source and object pins must remain unchanged.

| Case | Newly checked | Reused | Closure accepted | Remaining | Current stopping point |
|---|---:|---:|---:|---:|---|
| 11_144 | 8 | 302 | 310/310 | 0 | accepted |
| 20_34 | 9 | 265 | 274/289 | 15 | SeedGroup15Part2_10OOMV59, -9, 35.292s; singleton row 5 |
| 21_23 | 14 | 292 | 306/317 | 11 | SeedGroup1Part2_19, -9, 34.996s |
| 21_26 | 2 | 285 | 287/298 | 11 | SeedGroup3Part2_14, -9, 33.721s |
| 22_25 | 2 | 274 | 276/294 | 18 | SeedGroup4Part2_18, -9, 36.788s |
| 22_26 | 11 | 326 | 337/425 | 88 | SeedGroup13Part2_18OOMV511, exit 1 (unused simp arg hj), 2.929s |
| 23_23 | 10 | 694 | 704/764 | 60 | SeedGroup6Part2_24OOMV44, exit 1 (unused simp arg hj), 3.116s |
| 23_24 | 8 | 239 | 247/290 | 43 | SeedGroup2Part2_2, -9, 41.247s |
| 23_26 | 12 | 338 | 350/370 | 20 | SeedGroup0Part2_21, -9, 38.958s |

Six -9 stops are memory failures corroborated by the runner kernel journal, not proof counterexamples. The two v5 column-split glues failed strict lint, despite their checked column leaves. Remaining count 266 refers to the previous closures, not the expanded V6 closures.

## Immutable artifact receipt provenance
| Case | Artifact ID / run | ZIP SHA256 |
|---|---|---|
| 21_23 | [16963557344](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718110474/artifacts/16963557344) | d1403314e73228bb571750c4825ef29a70117750f20e2dd2a4ccd68b5e7e35f5 |
| 22_26 | [16963200870](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718114997/artifacts/16963200870) | 1f706e741a7769a06fb1974a0b8440643a594b01cf6fb4c1f8d1f82845138ebc |
| 23_23 | [16963535086](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718121121/artifacts/16963535086) | 681184041a1f016dd1f878161b8dfca33dc0e1e2ed7e3603c55218ef1e247be9 |
| 23_26 | [16962344459](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718125598/artifacts/16962344459) | 499fa16208b6a40c090863095485055ff686d5fd649326b915ebcc57dc1ae288 |
| 21_26 | [16963235467](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718130813/artifacts/16963235467) | 7ef3f3fd255a28672a8aef4022e1e5166ca8ac3ada68a25335d6a8922b764df9 |
| 23_24 | [16963258726](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718137438/artifacts/16963258726) | 5abba1ed8ba45e21d52dacd3bbd640971251b4645ccb1c4d3c465de827d4945e |
| 22_25 | [16961594569](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718137438/artifacts/16961594569) | 6bef45d176c89860f83ed1b8c56d30b22e868f7b7c4a7d8cfa354aadaa7adbfe |
| 20_34 | [16963477023](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718143949/artifacts/16963477023) | d7e70b087fda5a9312b68aab99be128f1a6aecd631d9a07f0a5fc44544a803cb |
| 11_144 | [16963311096](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49718149342/artifacts/16963311096) | 56a56af892e3f08eef880a9320887bcd43187c57c421a3c4f7dba7404ac8f428 |

## V6 correction
`Friedland/Lean/H2Integration/finite/oom_interval_recovery_v6.py` commit `e381b433c8d925249ba8a3a6f4e22cf808f1852c`, SHA256 `08788eeb0e77309cd20d4fad150a012140cfd13e94d6c58e5b3aef69a52e8dcf`.
Preflight pins all 266 unaccepted candidates and rejects direct dependencies of accepted modules. Only exact matching direct residual intervals longer than one row are proactively split, plus target singleton (20,34) column cuts (<=128) and target (23,24) label cuts (<=16). Previously accepted V5 column leaves and all other accepted source/object pins remain intact. In the two unaccepted V5 glues replace `Fin.ext (by simp [hj])` with `Fin.ext ((congrArg (fun x : Nat => row+x) hj).trans (Nat.add_zero row))`; retain strict lint. Python syntax, two-level driver simulation, exact failed-source pins, original target statements and non-target byte comparisons passed offline. NEW LEAN CHECKS PENDING.

## New runs
| Workflow | Commit | Run | Initial status |
|---|---|---|---|
| isolated-21-23 | `2804bbb8e922c706e166992ac56430c5d5c0e3e2` | [49723442439](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723442439) | in_progress |
| oom-22-26 | `026148bbf54c3fd214112b08df2ec50621c6ebfd` | [49723446939](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723446939) | in_progress |
| weight-micro | `560886b42f901da91855c196d6369be219636e8f` | [49723452122](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723452122) | in_progress |
| oom-23-26 | `0cef7c7bb6ba1c4c1c9445adaed77f3223e526dd` | [49723458442](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723458442) | in_progress |
| oom-21-26 | `436bc31d7a4c5c3bc1021ba3f5b248045940949d` | [49723461774](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723461774) | in_progress |
| oom-frontier-pair | `2a5788c452583fd48e17166c342970b60a90293a` | [49723467537](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723467537) | queued |
| oom-20-34 | `a317320ee4f3d4531bedb2e4f95063f23506a281` | [49723472668](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49723472668) | in_progress |

All eight cases assigned across seven workflow runs. 9 GiB cgroup, 1500 s checking window, 35-min job timeout; pair has max-parallel 1. Official SquareAssembly/ReviewSquare endpoint sources are unchanged; final combined dependency-closure replay, axiom audit and official submission are NOT complete. No new upstream PR was submitted.