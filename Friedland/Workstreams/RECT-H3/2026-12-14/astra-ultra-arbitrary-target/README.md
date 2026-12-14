# RECT-H3: continuation toward all admissible formats (2026-12-14 JST)

The target is the exact [RECT-H3](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3), and on the registered split its [remaining child](https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H2.R1.H3.R1.H2). Here (4≤a≤b<c<(a−1)(b−1)), the required number of points is the dimension-count ceiling, and fixed genuine integer factors must be chosen before the target tensor. The registered remaining child excludes the four already-separated families ((4,b,b+1),(5,b,b+1),(4,2k,2k+2),(6,2k,2k+4)). The unrelated AUX-R2.H3 claim is not used. The previous square and rectangular H2 mathematical work is not being redone; formal/official acceptance is a separate status.

## Continuity and references

Baseline: [8c90f442](https://github.com/miracleyacchi-lab/open-math-research/tree/8c90f442e01f04626716a235d2b2e1dad5826a9b/Friedland). Use the preceding [corpus and upstream audit](../../../SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/AUDIT_AND_SMALL_GRID.md) and [low-L multiple collision](../../../SHARED-GEOMETRY/2026-12-14/astra-ultra-integrated/RECT_H3_MULTI_COLLISION.md); review changes since that inventory. This does not assert independent reproof of all previously archived configurations. The exact registered step and proof/CI status are distinct from mathematical statements in working notes.

Primary comparisons: [Friedland §5–6](https://arxiv.org/abs/0805.3777v5) for the rank target and critical boundary, [Abo–Ottaviani–Peterson](https://arxiv.org/abs/math/0607191) for partial secant induction, and [Bruzda–Friedland–Życzkowski §4.4–4.5](https://arxiv.org/html/1912.06854v4#S4.SS4) for the differential criterion and known/numerical cases. [Merged #186426](https://github.com/lefttosolve2/open-math-agents/pull/186426) is a checked reduction, not a proof of its residual child. The strongest in-range proofs below are statements for unbounded sets of input formats, not inferences from finite verification logs.

## Results of this pass

| Direction | Exact advancement |
|---|---|
| [All widths at small residual](ALL_L_LOW_RESIDUAL.md) | With (L=a+b−2, r=ceil abc/(L+c), k=floor r/c, Δ=ab−r−kL), proves the original witness when (Δ≥3, k≥3Δ), with no further restriction on (L). At (k≥72) the cases (Δ≤2) are covered too. |
| [All sufficiently large comparable formats](BOUNDED_ASPECT.md) | Joint-output interpolation and multi-collision repair handle the complementary large residual. The two proofs together give H3 for (k≥294912, k^3≥8192L^2), without restricting the sign or size of the residual. For every fixed (M≥1), this includes all admissible (c≤Ma) once (a) is sufficiently large, not just an arithmetic progression of widths. |
| [High-defect Gale layer](HIGH_DEFECT_GALE.md) | For the different Gale defect (d=ab−r−(a+b−2)=b−1), all (a≥5, b≥a+12(a−1)) are covered without a remainder assumption, with a wider sufficient test in the paper. The (a=4) construction's layer is empty within the strict original H3 range. |
| [Odd blocks with two excess points](ODD_BLOCK_PLUS_TWO.md) | An exact local marked-block theorem for (n=kd+2) on an odd (d)-axis, including mixed rounding; gives full original-rank spanning for an explicit perfect infinite rectangular family. This does not require the bounded-aspect theorem. |
| [Adaptive graph incidence and historical obstruction](ADAPTIVE_GRAPH_INCIDENCE.md) | Stronger bad-pair dimension control, with compatible rank repair, and a proof for the historical family not accessible by disjoint splitting. See the exact hypotheses and separate finite anchor. |

The statements are mathematical proofs, with exact finite tests where noted. Arithmetic, mixed-Gale and reduced-conormal runs are not Lean kernel checks or Left to Solve acceptance. See [replay log](VERIFICATION.txt) and [checksums](SHA256SUMS).

**What remains:** the union shown here is not a proof of every admissible ((a,b,c)). In particular, the bounded-aspect theorem by itself leaves small formats and unbounded aspect ratios uncontrolled; the other criteria give extra ranges but do not exhaust that complement. This is not a new official submission or proof of H3 as a whole.
