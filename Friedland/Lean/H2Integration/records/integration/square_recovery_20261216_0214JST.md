# Square H2 — audited exact-resume ledger (2026-12-16 02:14 JST)

Previous: [01:15 ledger](square_recovery_20261216_0115JST.md) (commit 903f3994bdc447bfc34dcc101cf4dcc91de372b4).

**42/61 retained cases kernel accepted (30/40 small, 12/21 high).** Five new completed cases: 9_70, 11_45, 11_60, 12_45, 13_48. 771 fresh module records audited across 14 downloaded archives; every ZIP SHA256 matched GitHub Actions artifact digest. Source, object, successful logs, resource hashes and exact imported object dependencies were cross-checked against the full receipts. The five completed case axioms audits returned success. The previous 641 numerical proof modules remain accepted separately. The official endpoint has NOT been kernel accepted; no new official PR was opened.

| Case | Fresh | Reused | Accepted closure | Remaining | Case kernel accepted | Artifact/run | Fresh max RSS GiB |
|---|---:|---:|---:|---:|---|---|---:|
| 11_45 | 62 | 141 | 203/203 | 0 | true | [16905220301](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581080725/artifacts/16905220301) | 7.244 |
| 11_60 | 80 | 142 | 222/222 | 0 | true | [16903609956](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586570749/artifacts/16903609956) | 7.280 |
| 12_45 | 45 | 142 | 187/187 | 0 | true | [16907622219](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581080725/artifacts/16907622219) | 7.813 |
| 13_48 | 48 | 142 | 190/190 | 0 | true | [16904521783](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586570749/artifacts/16904521783) | 8.224 |
| 17_35 | 48 | 142 | 190/196 | 6 | false | [16904253097](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568859209/artifacts/16904253097) | 12.912 |
| 20_34 | 45 | 149 | 194/212 | 18 | false | [16905403764](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581080725/artifacts/16905403764) | 13.684 |
| 21_23 | 81 | 191 | 272/286 | 14 | false | [16902940583](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49581066006/artifacts/16902940583) | 13.912 |
| 21_26 | 73 | 193 | 266/278 | 12 | false | [16904844648](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586557993/artifacts/16904844648) | 7.140 |
| 22_25 | 21 | 175 | 196/230 | 34 | false | [16900904764](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603/artifacts/16900904764) | 13.878 |
| 22_26 | 54 | 180 | 234/274 | 40 | false | [16904438687](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586546089/artifacts/16904438687) | 7.846 |
| 23_23 | 79 | 600 | 679/714 | 35 | false | [16905671468](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586552601/artifacts/16905671468) | 7.184 |
| 23_24 | 9 | 174 | 183/246 | 63 | false | [16903366829](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49568843603/artifacts/16903366829) | 7.649 |
| 23_26 | 62 | 183 | 245/289 | 44 | false | [16905671905](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586564388/artifacts/16905671905) | 8.318 |
| 9_70 | 64 | 137 | 201/201 | 0 | true | [16908425934](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49586570749/artifacts/16908425934) | 6.910 |

Archive SHA256:

- 11_45: `fe5b547dee3f224ad5591c4655a9fe991aabee1dced01cd38c62284fba21692c`
- 11_60: `61e8aaa70b6a730286f88c17199696847f7eb32993d59a74d686b5d4f4c01521`
- 12_45: `d46db8380a625ec05c3cf682c965bace69e546a117a21fe1d633743e1949fc1c`
- 13_48: `5bdf444a169122a267ec21063261f3e605760eac172840f042848b8b0460e37d`
- 17_35: `8947c5f94d57be49439bd2d53c42559190191962d7ea567e24f0d6f11db5ee25`
- 20_34: `ccf85bb6f4b40c3fb1f9679c8b02a12bcf8e5eb319ca855d75021fcb5e6e80ac`
- 21_23: `fb06f2c26526419da2e620deac710fe4b430b695c15c090ca85437b6996372a4`
- 21_26: `aab5e1bf880fac05ec000e3c9040a9ddce1d7e43be6a46baff11a95e5d39fb29`
- 22_25: `2b66a9cbca97037ccd2e8ca2540ad0ad2db7a1ec1eedd9f7681a8416c0ef2801`
- 22_26: `dd2b695d3367022e9c31515a37a21ef33350f7c43c51d255a99fa8835718ec55`
- 23_23: `acb0eb449d479d6ad447d98abf2bca06fd0c1a4eca703d5d47a8cd6cc3075962`
- 23_24: `f6644e492614c12aac9b338b2eed55adf82a8b40243ef29c9a13b2895e06ed88`
- 23_26: `81802772a316b1bb2c0e79bae83c2fb8de8ec2a9a4fa8ac5dd44c5e95c6705c1`
- 9_70: `04a9fcd61c184c2f5237e61be33c7cdee6a88d1ce944d7cb3b6adc5a4fe50582`

## Recovery diagnosis

- Timeout (1500 s, incomplete, not mathematically rejected): 17_35 (190/196), 21_23 (272/286), 22_26 (234/274), 23_23 (679/714), 23_26 (245/289). Resume with the same source pins and fresh delta. The earlier namespace repair and label/weight range changes have passed intervening checks.
- 21_26: Lean exit -9 at 88.67 s in SeedGroup3Part2_13. Kernel journal explicitly reported memory cgroup OOM (anon-rss 9214452 kB, file-rss 5011864 kB). Prior label-range recovery passed and 266/278 modules accepted. Refine only failed residual matching declaration block, preserving its theorem statements and row predicate. Split its 13 rows to singleton proof intervals; existing joins and downstream module name retained. This is not a guarantee of singleton resource sufficiency.
- 20_34, 22_25: exit -9 at 29.898 and 27.873 s, respectively, in SeedGroup15Part2_2 and SeedGroup4Part2_2. Exact original labels function equality is checked by pointwise 16-row intervals and funext, as in prior successful label recovery. No journal confirmation for these runs: suspected OOM only.
- 23_24: exit -9 at 36.077 s in SeedGroup2Part1_2. No journal confirmation. Split layout checks into at most 32 rows and initial weight range into at most four rows; keep original statements, namespace and definitions.
- Source-pinned [v3 adapter](https://github.com/miracleyacchi-lab/open-math-research/commit/53a472f06e750138c2d5ffbabc6cb6ff4d99e3f3) (SHA256 dedb45516944078de506dd4907bef7cb01ac43f3b55f78321533f6c19f176a45). Python syntax, exact archived source hashes, interval partition, unchanged non-target source bytes, and absence of failed target in full accepted records/dependencies were verified. New generated Lean proofs not yet checked. Revised total closure sizes are 275 (20_34; 194 preserved), 298 (21_26; 266 preserved), 294 (22_25; 196 preserved), 290 (23_24; 183 preserved). No accepted generated sources rewritten.
- Strict checking configuration unchanged: 9 GiB cgroup, 1500-second window, 35-minute job limit. GNU time RSS is not cgroup peak, nor evidence of official checker compatibility.

## Nine new workflow runs

- [isolated-21-23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599509372) — commit 5bd614749a0a7660bd22701aefe5beeac45da2de; observed in_progress.
- [oom-22-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599515785) — commit 0b94664918527bcbc506d6d9b87bad029ec16308; observed in_progress.
- [weight-micro](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599525134) — commit 8123c915956d778cb447c6c11f06902eb0d7803c; observed in_progress.
- [oom-23-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599534467) — commit 95ed875a86e304d5d4bd21298f6aed8d25d4d5b4; observed in_progress.
- [resume-17-35](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599541345) — commit 1fe04ebbddbb76372ff4aa277ca49e764449cb5a; observed in_progress.
- [oom-21-26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599551695) — commit c3dea9c46c086a12477e5f37c42fd3d3150d8d4a; observed in_progress.
- [oom-frontier-pair](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599555512) — commit 0f76d076cab9e819e3b6a5220cfd1d5b47d76ae5; observed queued.
- [oom-20-34](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599558535) — commit 3d5510fcf441516a1268956245885831b1a6c901; observed in_progress.
- [last-frontier](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49599563110) — commit 3ba53ecba73de866256b25a38fcc2f560634a091; observed queued.

YAML, bash syntax, simulated artifact path and exact argument counts verified for all 16 new jobs. All seven previously unassigned cases (10_77, 12_71, 11_85, 13_83, 11_144, 12_145, 12_146) are now queued in dimension order, one at a time in their matrix. Earlier 12_46 (run 49581080725), 13_66 and 12_70 (run 49586570749) remain active/queued. All 19 outstanding cases assigned and zero unassigned; no duplicate live cases. LTS PRs 227367, 294544, 296080 all open and unmerged as of this observation. No official checker guarantee or submission status change claimed.
