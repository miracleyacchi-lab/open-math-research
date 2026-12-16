# Square H2 recovery 2026-12-16 17:09 JST (updated 17:11 JST)

## Verified facts

53 of 61 residual cases have previously recorded complete research-kernel acceptance. The eight pending cases gained 1,653 newly audited module checks. All eight archives, plus source-preflight, matched GitHub artifact SHA256s. Every new record's source, olean, Lean/kernel logs, dependency object hashes and available resource-log hashes were verified. No new explicit failure records; all eight runs used their 3600-second checking windows without reaching case endpoint. Source preflight succeeded (run 49735074800), 15,599 modules, all 61 case sources, 2,589 prior frontier pins exactly matched; after receipt audit all 4,242 cumulative frontier pins agree with that same full source closure. This is NOT a final kernel acceptance.

| case | newly checked | accepted/current closure | status |
|---|---:|---:|---|
| 20_34 | 184 | 580/1036 | bounded timeout |
| 21_23 | 176 | 517/1004 | bounded timeout |
| 21_26 | 263 | 661/1210 | bounded timeout |
| 22_25 | 221 | 561/1664 | bounded timeout |
| 22_26 | 253 | 746/1794 | bounded timeout |
| 23_23 | 184 | 993/2481 | bounded timeout |
| 23_24 | 156 | 501/2213 | bounded timeout |
| 23_26 | 216 | 665/2124 | bounded timeout |

Total per-case module occurrences (NOT unique): 5,224/13,526, outstanding 8,302; 21_23 and 23_24 closure counts increased due to the prior V9 split of unaccepted sources, not editing accepted sources. This is not a percentage of mathematical proof completion.

## Evidence

- 20_34: [run 49734989157](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734989157), artifact 16973468403, sha256:cee3bcea71d3015394e54dda61b0b471d9fcac68c77bc89719fa7fd19a5520fa
- 21_26: [run 49734992867](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734992867), artifact 16973756486, sha256:2f1557ab0ab7e6d9348c37cdf6bba264811980a51246ab2c96d0aae531d1772c
- 22_26: [run 49734994952](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734994952), artifact 16974121432, sha256:deb052edc7828989fd591d4f6c914ca950b8b0462c43c959289d253a8ce719b1
- 23_26: [run 49734999341](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734999341), artifact 16972614474, sha256:520b752cf9b28f3f78b43bd24cb20c73c455243578194ee31cac5ba1cea94cfd
- 22_25: [run 49735002107](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735002107), artifact 16973476763, sha256:f822125702cdf58392fc61f37c9859636c53f81d8f0a52c111d39161a05eeaba
- 23_23: [run 49735006220](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735006220), artifact 16972783765, sha256:ffa5ff474b097548591f5867a0870e35139dbb7d21a070bfc3223a1c2cccc229
- 21_23: [run 49735007580](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735007580), artifact 16973378904, sha256:a1a0c58944cb7d5238be6e7af69852cd95ce976b465c71ad122fb744793007fe
- 23_24: [run 49735011046](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735011046), artifact 16972993263, sha256:e5962121b326127441662c3271b8b98e2e81a25dd1ed84005cf5666b6cee38a4
- preflight: [run 49735074800](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735074800), artifact 16969584676, sha256:ff9031502a51c60b3a86885a01e323f4d740768b500c9f1dbad870eccfaac5fc

## Exact continuation

All eight workflow updates preserve the preceding V7/V9 driver commit, and add only the new exact receipt delta plus a 10,800-second checker window and 200-minute Actions timeout. No accepted proof source changed. The 9 GiB research memory cap and independent kernel checks remain. All eight runs observed in progress:
- oom-20-34: [run 49750280040](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750280040) (in_progress); c0800ed524208c1089b08f15616dc8ea92ae0751
- oom-21-26: [run 49750284383](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750284383) (in_progress); 8f2da7a9c2cf1958dedc59e7dbdf304b6d41bb2e
- oom-22-26: [run 49750287090](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750287090) (in_progress); 0bf5635d11cf2c11e07f7c95f241ff152c8a02f5
- oom-23-26: [run 49750289859](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750289859) (in_progress); 34f176b58ae86ac9d969fa7fa2489adbf9feddd9
- oom-frontier-pair: [run 49750295384](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750295384) (in_progress); b7576e4cc0a909da1da1245e8aa9c86c8485ef2c
- weight-micro: [run 49750299826](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750299826) (in_progress); eeb332cb7de6e661793a995c2f44d48ed8520fad
- isolated-21-23: [run 49750303546](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750303546) (in_progress); 8ecc4c8dd31e50ae276f7416286b7e2d735febd2
- oom-23-24: [run 49750308214](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49750308214) (in_progress); 755feb089c11e3ad9a9680a14dcce54ea16e276a

## Final integration readiness

- Updated 142-artifact checkpoint manifest: square_checkpoint_inventory_20261216_1709JST.json, commit acf1a00c379a1defa9be7f58a3f0f6060e724e98.
- Exact offline replay gate: finite/audit_final_replay_inputs.py, commit ca4bfd81035a4e25b017fb7950e870d915eceb75. Synthetic test accepts complete dependency-closed mock inputs with only two endpoints outstanding and rejects mismatched dependency object hashes. Real partial local audit: 62/142 archives present, 4,071 matching source records; no complete dependency replay possible because baseline archives absent locally. No claim of integration readiness; before final replay all prerequisites and inputs must be present. None of the prior accepted source files are changed.
- Upstream PRs #294544, #296080, #227367 all observed open/unmerged; no upstream mutation. Keep existing one-batch guarded submission strategy.

