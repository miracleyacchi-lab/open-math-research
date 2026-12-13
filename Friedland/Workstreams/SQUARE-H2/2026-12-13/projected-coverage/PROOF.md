# Connecting the projected certificates to square H2

The target is the H2 in [the official reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2.R1.lean). The verified endpoint is an implication. Its hypotheses are explicit Lean arguments.

## Coverage

The earlier proof asked the kernel to decide a quantified implication over each finite interval of widths. In the isolated coverage build that computation crossed a local memory guard at 5,337,536 KiB of anonymous memory. The revised [CompleteCoverage.lean](../complete-coverage/CompleteCoverage.lean) retains the same intervals, reference tables, entry order, and statements of all 24 coverage theorems.

For each width $m$, the Boolean test accepts when $m<a$, when the width-two recurrence applies, or when $m$ occurs in the existing table. The theorem `sound_scan` proves the required lookup by induction on the upper bound. The first two alternatives contradict the anchor conditions. Each scan and every index-to-pair reference check is discharged by `decide +kernel`. The revised coverage and final assembly compiled together in 63.7 seconds with a sampled 2,440,236 KiB peak of anonymous memory. The independent kernel replay took 51.8 seconds. These measurements are local to the last group of declarations.

## Exact remaining inputs

The growth lemmas reduce the original quantifiers to anchor widths. The input `old` asks for bounded witnesses at the first 535 indices, consisting of 495 scheduled and 40 middle entries. The next 107 entries require `LiteralCertificates` from the [projected cases](../projected-cases/ProjectedCases.lean). The new bridge checks the original index offset and derives each bounded witness using the same core theorem. The compact generator compares the shared declarations before assembly. The last input `UniformInput` asks for witnesses for $8≤a≤m$ with $a≥32$ or with $a≥21$ and $m≥2a$. No axiom, precomputed rank claim or external computation supplies these inputs.

## Local reproduction

Run `python3 scripts/friedland_compact_body.py square-coverage /tmp/SquareNew.lean` from the repository root with a fresh output path. The generated proof body has 367,449 bytes and SHA-256 `b79f78a85f642566cab9d5ed02d9b3821f89e661ea9005a0f5e94af088647e8d`. The upstream restricted code scan passed. This is a partial proof, with no declaration of an official solution.

The complete generated body was also checked in one piece using Lean 4.33.1 with one worker, `-DautoImplicit=false` and `-DwarningAsError=true`. The build took 250.0 seconds with 3,267,900 KiB peak sampled anonymous memory. Replaying that module with leanchecker succeeded in 75.2 seconds. These measurements include the coverage and geometric implications but no implementation of the three remaining proof inputs.

A separate module importing the generated file copied the official H2 definition verbatim from the blob in TARGETS.json. It verified equality with `ResearchVerification.Friedland.H2AnchorEquivalence.H2Exact` by `rfl`. The endpoint axiom audit returned only `propext`, `Classical.choice` and `Quot.sound`. The hypotheses of the endpoint remain arguments.
