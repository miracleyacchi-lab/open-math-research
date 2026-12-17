# Rectangular H3: the actual nodal factors and SECTOR local rank

Continuing the [paper-first large-axis audit](../PaperProofFromH3-LargeAxis/Main/PROOF.ja.md), parent commit 26e3d507bd9b35d317b176569c11304e5820eb39. The earlier [exterior and FIRST_1000 packet](../PaperProofFromH3-ExteriorAndFirst1000/README.md) supplies the middle steps. This packet expands previously named dependencies of that route.

| Item | What is proved or audited here | Scope boundary |
|---|---|---|
| [Saturated nodal factors](Factors/SATURATED.md), [dimension count](Main/NODAL-INCIDENCE.ja.md) | Actual conormal specialization, reduction over a PID, both factor equations even when a sample drops rank; the **sum** of the two rank losses is at most \(Nk\) by one matching minor of the product. Pair equality and kernel costs are counted in distinct projections, with the correct free gauge. | FIRST_1000 long-ratio branch, not a claim on the other open premises. |
| [Actual divided columns](Divided/PROOF.md) | The cancellation uses a genuine successor tangent arm in the same configuration. The order of the perturbation limits keeps rows in their assigned receiver; the receiver minor opens intersect on one set of marks. | The local-combinatorial rank step is separate. |
| [Local G52B ranks used by SECTOR](LocalRank/G52B-SECTOR.md) | Both tests: full rank on the \(k\)-column private block, independent rows on its \(k+1\)-column enlargement. Explicit exponent allocation, true boundary row cancellation, and the lift to actual quotient data. | Positive allocations with \(p\ge3\ell,\ \ell\ge d+2\); not arbitrary usage of G49/G51/G52. |
| [Near-diagonal small gaps](Near/RECEIPT.md) | \(1\le D<100\) arithmetic and branch dispatch, including quarter-rounding, odd first gap, and common configuration even when a low donor has only ordinary rows. | The distinct single-donor local tests referenced by SPLIT_GLOBAL remain inherited there. |

These are paper derivations and exact local rank statements, not numerical rank sampling, Lean work, or an official acceptance. Not all H3 branches or every inherited atomic lemma have been independently established.
