# Square H2 recovery — 2026-12-17 06:38 JST

All three jobs from the 20:20 JST continuation ended with GNU timeout exit code 124 at 00:54–00:55 JST, not a recorded module failure. Archived full/delta receipt checks passed against pinned source preflight 17002191079. Archive ZIP digests matched GitHub metadata, and every fresh source/olean/Lean log/kernel log/audit/resource digest and dependencies passed the exact receipt audit. No failed or blocked modules. Individual roots not accepted yet.

| Case | Previous | Fresh | Now | Closure | Remaining | Artifact |
|---|---:|---:|---:|---:|---:|---:|
|23_23|1498|848|2346|2481|135|17019765789|
|23_24|959|1105|2064|2213|149|17020520432|
|23_26|1147|645|1792|2124|332|17019476632|

Fresh total 2598; remaining case-local 616. Previous independently exact global closure 11816/15032; expected global closure after adding new receipts 14414/15032 (95.89%), with 618 missing including SquareAssembly and ReviewSquare. This number is provisional until independent global audit passes. Individually accepted case roots still 58/61.

New inventory commit 53bfaa83f9d8777b48f92027381a1d9cb5ec7702, SHA256 de5d6ce14401bf6daae28d3fcda14d6aecffe32cbf40c807efb7e4248cd134c9; 155 archives, existing 152 unchanged. Delta source pins commit 288274468bbf1f649d8fbac1f5a3a01823454301, SHA256 3b46973e85c9c706cdc291640ffcd7bf5909d4ed711c244fa395f8815a424d42. Local old-pin input reconstructed from exact prior replay artifact 17004808057 (digest d2ec5f9c6ec2eb0550d886fe95bfcf59a9e2872fff24e15fd0f839383f79022d) and exact source preflight, not the lost local 9330-frontier TSV. The 11816 already selected source pins are all preserved; 2598 unique additional pins. New delta register produced no final pin manifest.

Generated and syntax-validated pinned continuation workflows using the prior script, downloading latest ZIP by exact ID and SHA256 before reuse. Original source refs, driver, checker flags, 9 GiB cap and 16200s window unchanged. No validated Lean files modified. New run links:
- [23_23](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49910932639), commit 57243eae14fc27736ca7091adddc10d0040dd5ae.
- [23_24](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49910937604), commit e4eb6ef0e2089f383db48c299380629db1553c5c.
- [23_26](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49910941965), commit 97b601322efc995e7abe53c1f1bb92bfa85b5c1a.

Independent full archive audit [run 49911127621](https://github.com/miracleyacchi-lab/open-math-research/actions/runs/49911127621), commit d53b199665705f4b158190e3bf7476130bb35c7a, checks 156 ZIPs (155 + source), exact 2598 new pins, expected global closure 14414 and remaining 618. Still in progress as of 06:38. No final endpoint job triggered yet.

Upstream PRs 294544, 296080 open/unmerged; no new submission. H3 independent research audit 21 commit 1e2b641ad356912de65f387383da829bff2fff8e establishes mixed private conormal dimension formula and reports independent 17/17 direct self cases; 743 ordered-pair residual systems not replayed in that audit, no additional Lean acceptance. Latest found H3 Lean wave remains Wave 25 (90d82a5e102efe99c1f05a7ffe30e532022c1133).
