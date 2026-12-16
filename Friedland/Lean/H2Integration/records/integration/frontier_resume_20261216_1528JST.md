# Square H2 frontier continuation — 2026-12-16 15:28 JST

The 61-case residual inventory remains at 53/61 fully accepted research cases. The eight outstanding cases remain open. No official endpoint acceptance is claimed. Previous accepted proof bytes are preserved.

The 15:23 artifact audit verified 531 new checked module records, including source, olean, check log/resource and dependency hashes. 2589 distinct audited frontier source pins are now recorded in frontier_checked_source_pins_20261216_1527JST.tsv (2058 previous + 531 new).

| case | cumulative accepted modules / current closure | last result |
|---|---:|---|
| 20_34 | 396/1036 | bounded timeout |
| 21_23 | 341/446 | OOM on unchecked SeedGroup1Part2_21OOMV62 |
| 21_26 | 398/1210 | bounded timeout |
| 22_25 | 340/1664 | bounded timeout |
| 22_26 | 493/1794 | bounded timeout |
| 23_23 | 809/2481 | bounded timeout |
| 23_24 | 345/596 (prior valid checkpoint) | V8 generation failure caused by non-idempotent import registration; no accepted records in latest run |
| 23_26 | 449/2124 | bounded timeout |

V9 fix: register exact new pins idempotently for 21_23 (105 unchecked) and 23_24 (251 unchecked), with dependency audit showing no accepted source depends on an unchecked source. Six timeout-only cases continue exact V7 source generation with no proof changes. Repeated registration across independent import contexts passed locally; Lean execution of V9 is pending. Research checker window extended to 3600 seconds (80-minute job timeout); this is not the official checker resource limit. All eight jobs and full source-only preflight were observed in_progress. Preflight does not perform Lean kernel checks.

## Previous artifacts

- 20_34: [run 49727056029](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727056029), artifact 16968520123, sha256:87b6c5f3dd641a16ecbc2d072d839c53ad51863b6e51c4d729862586bb4402bb
- 21_26: [run 49727058301](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727058301), artifact 16967364257, sha256:4454ba6d24b002154baba0230881eb91a2e3b2be1c291e539250e89edecf9f86
- 22_26: [run 49727062112](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727062112), artifact 16968340968, sha256:bb33d6bae14b3c7006659a31ea206f2833c4325a9acf9d1629dfb99e9a9e9c43
- 23_26: [run 49727065680](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727065680), artifact 16967953191, sha256:5acad19e8d958650939742f2f004022aea9a785354180166b9c54b65645a2075
- 22_25: [run 49727068122](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727068122), artifact 16968161126, sha256:9cadfd8b25485a41180e176feff1311f296f6871a3b40b6d7e2081d77eced5be
- 23_23: [run 49727071000](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49727071000), artifact 16967961688, sha256:5b83d7b8a975531b4256bf3aebc5a45a5e3d3b7d667e041f785df44a421da09d
- 21_23: [run 49729151132](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729151132), artifact 16966674528, sha256:ec43d38ff756b3a7ecec58b3bc719500da5de1526740355d835a03b3b562db55
- 23_24: [run 49729153828](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729153828), artifact 16966049928, sha256:869941a9d678d94ea8592e5d779079e59961de0e49522651af7395433ace9f1b
- preflight: [run 49729236932](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49729236932), artifact 16967850305, sha256:f5a596465b86742de0ebf1903bfeb803e6971e79e3e41c391ac242265a8a2de9

## Continuations

- oom-20-34: [run 49734989157](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734989157) (in_progress); commit c6b3380d83c3b693764daec94890efc73dfb54d6
- oom-21-26: [run 49734992867](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734992867) (in_progress); commit e40a506fe46b9145f967259db1b7aa1d0277aec4
- oom-22-26: [run 49734994952](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734994952) (in_progress); commit 9ba49552e786537697791f1ae25cbe0efb3d0fd8
- oom-23-26: [run 49734999341](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49734999341) (in_progress); commit baf3b3519e5e2ff1687e1f91b3877cddf0ae661e
- oom-frontier-pair: [run 49735002107](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735002107) (in_progress); commit a5cf124e28d44cf74db8a1c715238616a2e5b07e
- weight-micro: [run 49735006220](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735006220) (in_progress); commit 0e11f863d4dd6eb44c881a1e1869f60ec57e6732
- isolated-21-23: [run 49735007580](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735007580) (in_progress); commit e15ea2b729121665944ad07e08fb02f967ffa2d2
- oom-23-24: [run 49735011046](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735011046) (in_progress); commit 2585074c489f4de182cc375a3b27161d0a6c92ca
- preflight: [run 49735074800](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49735074800) (in_progress); commit f8d4623e8e6399ee4da7174d8f82aa02c38699d8

## Submission strategy

Keep existing upstream PRs unchanged; wait for the exact rectangular root PR #294544. A replacement local submission wrapper groups all still-unmerged 25 descendants in one PR, retaining unchanged archives and historical verification records. It reruns current lint and requires current checker/ancestor pin matches and no overlapping PRs. No official PR was newly filed in this turn. This is independent of square H2's remaining verification.
