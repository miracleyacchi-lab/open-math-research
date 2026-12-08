# Research history, exact scope, and primary-source comparison

2026-12-08 JST. The assigned target remains
`Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`.
The statements in this bundle are paper proofs and exact computational
certificates with the individual scopes stated below.

## 1. Definitions retained

For a complex format `(a,b,c)`, generic rank is the CP rank on a dense
open set. The original conjecture concerns the critical range
`3<=a<=b<=c<=(a-1)(b-1)`, excluding `(3,2p+1,2p+1)`, and predicts
`ceil(abc/(a+b+c-2))`. The present assigned square branch has `b=c=m`.

An actual tangent at `(x,y,z)` is the sum of the three spaces
`A tensor y tensor z`, `x tensor B tensor z`, and
`x tensor y tensor C`. Its conormal is their algebraic annihilator.
Every repeated occurrence of a factor in the new constructions is the
same factor. The generic-rank assertion is distinct from a bound on the
maximum rank of every tensor.

The fixed integer-factor conclusion uses one nonzero maximal minor of
the original tangent matrix and the grid `0,...,2am^2`. The factors are
chosen before the arbitrary target tensor. Quotient equations and jets
are used only through proofs returning to this original matrix.

## 2. Incremental audit of the existing research

The mathematical starting snapshot is
`379710d8598533955cb30991f5e45adf193c2632`. It contains the previously
reviewed full nu3 detector and both-parity five-sixths tail in
`../beyond-common-reserve/`. Its history audit incorporates the earlier
complete indexed source-integrity audit: 329 ledger headings, 1,322 old
Friedland paths resolving to 1,105 contents, and 41 chat-catalog blobs.
Those are source-integrity counts, not a claim that every archived
argument was independently reproved or Lean compiled.

This continuation read the latest ledger and the proofs actually used
here, including the full old nu1 theorem, actual overflow and star
corrections, unrestricted-core openness, ordered allocation, earlier
pair/triple/four-slice local formulas, primitive Pluecker divisibility,
and the collision/attainable-kernel branches. Their exact commits,
SHA-256 values and Git blobs are pinned in the source manifests.
The new nu1, tail, donor and five-slice proofs received independent
reviews against their final content hashes.

Between the starting snapshot and the Lean repair commit
`9c881cd70fe8cd8575a1c28f7db039f8b83958cd`, `git diff --name-only` shows
no committed changes under `Friedland/`. The Friedland ledger blob was
`d4ab4c56451d69e99f598da9876a1b1f3c5022fe`. Concurrent changes in that
interval concerned Erdős research and the verification repair; they
are preserved. Publication of this bundle must append to the latest
ledger, use the latest base tree, and advance main with an expected-head
nonforced update.

After that successful repair, main advanced to
`0bea10d4cb69d57df173605e10be11ba14f9c4a9`. The new Friedland
whole-relation jet paper, its ledger entry, the new active Lean module,
and the report accompanying nine archived submission candidates were
read during final integration. Their relationship and verification
boundaries are documented in
[CONCURRENT_RESEARCH_RECONCILIATION.md](CONCURRENT_RESEARCH_RECONCILIATION.md).
The active tree now has 265 modules, so the earlier 264-module success
is not used as evidence for the new module. All concurrent additions
are preserved in the publication base.

## 3. What is new relative to the fixed research snapshot

| Result | Previously available | This continuation |
|---|---|---|
| Full nu1 detector | `5gamma<=3a` | `7gamma<=5a`, odd `a>=97`, entire actual core |
| Both-parity square tail | `5a^2/6+O(a)` | `11a^2/14+O(a)`, odd `a>=257`, exact critical count |
| Several actual receivers | General jet transfer criteria and finite simultaneous examples | Explicit repeated-pair donor theorem, tagged triple receivers, localized simultaneous jets, and an integer sufficient criterion |
| Five-dimensional first groups | Variable-d satellite theorem at `E=0` | Exact partial conormal with every external first-arm prefix in the proved range |
| Pure-allocation bound | First group sizes 2,3,4 | Also size 5 for all odd `a>=13,m>=a` |

The new five-slice bound is compared only with the specified prior
2/3/4 allocation criterion. Counts of improved bounds or zero bounds in
that comparison are not counts of previously unknown tensor ranks.
Retain all prior bands, isolated formats and stronger special results.

## 4. A corrected overlap assessment

The near-cube family examined in the old collision experiment is
`m=3(G+1), a=m-1, r=m^2/3`. Friedland's Section 5, equation (5.6),
already lists `(n-1,n,n)` with `3|n` as perfect. It also follows from
the repository's earlier local formulas and primitive Pluecker theorem:
promoting the mixed point into the pair group yields generic corank
at most `2G<m`, while `gcd(r,m)=m` divides that corank.

`matrix/NEAR_CUBE_SCOPE_AUDIT.md` checks the local hypotheses explicitly,
including the older pair theorem's external-count inequality.
`literature/NEAR_CUBE_OVERLAP.md` records the primary-source comparison.
The new localized donor arc is a complete simultaneous actual
construction, but its near-cube rank conclusion is not new coverage.
It also does not prove the different, previously proposed single-mixed-
point normalized determinant. The general donor criterion and its
nondivisible critical example have their own explicit hypotheses.

## 5. Primary sources checked again in this continuation

Only primary research papers, the authors' survey, and the official
formal statement are used for the mathematical comparison. A bounded
current search was also made for Friedland generic rank and Segre
nondefectivity work. This is not a claim to have enumerated every
worldwide or private manuscript.

| Source | Exact use and limit |
|---|---|
| [Friedland, arXiv:0805.3777v5](https://arxiv.org/html/0805.3777v5), Conjecture 5.1 and §5 (5.6) | Original generic-rank target and the already known near-cube perfect family. |
| [Abo–Ottaviani–Peterson, arXiv:math/0607191v3](https://arxiv.org/html/math/0607191v3), Theorem 3.5 | The actual partial-tangent hypotheses and abundance conditions must be proved before induction. Separate dimension totals do not supply them. |
| [Bruzda–Friedland–Życzkowski, arXiv:1912.06854v4](https://arxiv.org/html/1912.06854v4), Conjecture 4.12 and §§4.4–4.5 | Distinguishes generic rank from maximum rank, and records known theoretical and finite numerical ranges. Finite ranges are not arbitrary-dimensional proofs. |
| [Blomenhofer–Casarotti, arXiv:2312.12335v2](https://arxiv.org/html/2312.12335v2), Theorem 4.8 | Its generic-rank upper bound has additive affine Segre dimension. That estimate alone does not give the exact critical ceiling used here. |
| [Jagiełła–Jelisiejew, arXiv:2604.24879v3](https://arxiv.org/html/2604.24879v3), §1.5.2 | The September 2026 version discusses general Segre nondefectivity as open; concise secants supply a possible approach, not a complete proof of this target. |
| [Cruickshank–Mohammadi–Nixon–Tanigawa, JLMS 70633 (2026)](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70633) | Current algebraic rigidity/identifiability framework; retained as comparison, not an unproved extra input to the new local lemmas. |
| [Official FormalConjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Arxiv/%C2%AB0805.3777%C2%BB/TensorRank/) | Exact `IsGenericRank` definition and unchanged parent target. The local dependency is pinned at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. |

This continuation did not edit or submit to an official conjecture
repository. The full
parent and the new geometry's Lean formalization remain separate open
obligations.
