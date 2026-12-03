# Friedland 7×m×m: complete paper-level finite-seed route and exact verification

**2026-12-01, status: mathematical construction with finite-field certificates; NOT an integrated Lean acceptance of H1 or of the original Friedland conjecture.**

Official reduction PR: https://github.com/lefttosolve2/open-math-agents/pull/169348

## Exact target and why finite-field arithmetic proves a complex statement

Let `Spans(7,m,m,r)` mean there are `r` triples of vectors `(x_t,y_t,z_t)` such that the linearized tensor map

    (u,v,w) -> sum_t (u_t ⊗ y_t ⊗ z_t + x_t ⊗ v_t ⊗ z_t + x_t ⊗ y_t ⊗ w_t)

is surjective onto `C^7 ⊗ C^m ⊗ C^m`. Its integer coefficient matrix has `7m^2` rows and `r(7+2m)` columns. Each entry is the product of two coordinates. An *exactly computed* full row rank modulo any prime implies some maximal integer minor is nonzero, hence full row rank over `C`. No floating-point rank, approximate nullspace, or probabilistic genericity assertion is needed.

The submitted reduction's H1 is **stronger than Spans only syntactically**, because it asks for factors bounded in `Fin D`, where `D=14m²+1`. But full-rank over `C` makes a maximal minor a nonzero polynomial of total degree `2*(7m²)` in the coordinates. A nonzero polynomial of total degree at most `2N` cannot vanish at every point of `{0,1,...,2N}^s`. Consequently a full-rank specialization exists over that integer grid, and gives exactly the `Fin(2N+1)` coordinates required by H1. (Alternatively, the conditional Lean lemma `CriticalReduction.bounded_of_witness` in the recovered original scope records this conversion.)

## Newly replayed exact arithmetic

A deterministic SHA-256 rule constructs integer factors in `{1,...,100}` for each width; the rule is in `check_tangent.py` and does not rely on NumPy's random generator. `check_tangent.py` forms the actual tangent rows and checks every expected coefficient by direct triple-index formulas. Exact Gaussian elimination mod 101 gives the full row rank for **each integer m=7,...,22**, including 21 and 22 beyond the BFZ24 numerical range quoted in the original problem statement. There are no assumptions about the behaviour at larger m. For m=7,10,21, an independent Kronecker-product construction and a transposed elimination modulo **103** were also successful (`second_prime_audit.py`; only these three cases were completed). The same actual integer factors have values <D at every listed m.

|m|r|rows|columns|rank mod 101|
|--:|--:|--:|--:|--:|
|7|19|343|399|343|
|8|22|448|506|448|
|9|25|567|625|567|
|10|28|700|756|700|
|11|32|847|928|847|
|12|35|1008|1085|1008|
|13|39|1183|1287|1183|
|14|42|1372|1470|1372|
|15|45|1575|1665|1575|
|16|49|1792|1911|1792|
|17|52|2023|2132|2023|
|18|56|2268|2408|2268|
|19|59|2527|2655|2527|
|20|63|2800|2961|2800|
|21|66|3087|3234|3087|
|22|70|3388|3570|3388|

From the archived previously tested original-`Border` and original-`Spans` definitions (not merely matrices of a coincidental size), I independently replayed the following finite certificates:

* s28: `Spans 7 28 28 90` over GF(2), actual matrix **5488×5670**, full row rank.
* b10: `Border 7 10 2 28 7` over GF(11), actual boundary matrix **308×329**, complete right-inverse identity `AB=I` checked entrywise (94,864 entries).
* b28: `Border 7 28 2 90 7` over GF(11), actual boundary matrix **812×829**, complete right-inverse identity `AB=I` checked entrywise (659,344 entries).
* b85: `Border 7 85 2 289 7` over GF(11), actual original boundary matrix **2408×2423**, full row rank. It was checked by the old quotient+direct algorithm and independently by transposed elimination on the entire original matrix.
* s85: replayed the 175-row/177-active-column original GF(3) local right inverse from the historical 7×85 grid construction. The prior pinned job separately accepted the original private `Spans 7 85 85 289` in the Lean kernel (`SixSliceCertificate.Grid85.square85`, success marker `ORIGINAL_GRID85_SPANS_KERNEL_ACCEPTED`). The local 175-row block alone is not a fresh compilation of the global s85 theorem.
* b15: direct GF(2) boundary rank **448×467**, full. 7×13,15,17 direct GF(2) base ranks also replayed. Prior pinned jobs for b9 and b15 checked the actual private `Border` in Lean and were independently located in the archived CI logs.

These are **arithmetic checks**. The surviving four formal obligations in the older 12-seed Lean closure remain `s28, b10, b28, b85`; no same-file complete Lean acceptance of all four occurred in this session.

## Why these finitely many widths cover infinitely many widths

The pinned same-source Lean theorem `SixSliceTensor.seven_square_spans_of_seeds`, and its bounded variant, have 12 explicit inputs:

    s7, s8, s9, b9, s15, b15, s85, b85, s10, b10, s28, b28.

It uses the exact old `Spans` and `Border` definitions plus the verified `Cross 7 2 7` growth ingredient. A `Border(a,m,2,r,7)` certificate provides the derivative on the two added rows and columns, using *only the genuinely permitted old-point new-axis variations and seven new tangents*. The independently chosen base and border witnesses can be made simultaneous using nonzero determinant polynomials on their shared old-point variables. The original Lean source `SixSliceTensor.Growth.surjectivity_polynomial`, `avoid_two`, and `simultaneous_surjectivity` proves this generic synchronization. Therefore, combining a base certificate with its border certificate is mathematically legitimate even when their displayed factors differ.

The growth theorem then gives:

    Spans(7,m+2t,m+2t,r+7t)   for t>=0,

with the appropriate original starting width m and r. The width classes and the expected ceiling are:

* m=7,8: separate bases (s7,s8).
* odd m=9,11,13: grow from s9+b9, r=25+7t for t=0,1,2.
* odd m=15,17,...,83: grow from s15+b15, r=45+7t for 0<=t<35.
* odd m=85,87,89,...: grow from s85+b85, r=289+7t for t>=0.
* even m=10,12,...,26: grow from s10+b10, r=28+7t for 0<=t<9.
* even m=28,30,32,...: grow from s28+b28, r=90+7t for t>=0.

All arithmetic matches `r(m)=ceil(7m²/(2m+5))`. In the unbounded ranges this follows from the *symbolic* inequalities:

    even m>=28: r=(7m-16)/2,  r(2m+5)-7m²=(3m-80)/2>=0,
                                     (r-1)(2m+5)-7m²=(-m-90)/2<0;
    odd m>=85:  r=(7m-17)/2,  r(2m+5)-7m²=(m-85)/2>=0,
                                     (r-1)(2m+5)-7m²=(-3m-95)/2<0.

The two finite midranges similarly reduce to linear inequalities, and `check_widths.py` independently tests every integer 7..10,000. **The symbolic arguments, not the finite test, prove the infinite assertions.**

Consequently the 12 finite inputs, when accepted as mathematical facts via the exact integer/finite-field certificates and prior checked base/border results, give a **computer-assisted mathematical route to the complete 7-slice square family H1 for all m>=7**. It is distinct from an official Lean-kernel proof of H1: four large finite facts still require formalization and simultaneous integration within the exact official single-file rules. The other reduction child H2 (a != 7) remains open. Thus the original Friedland conjecture is not solved.

## A structural obstruction: coordinate-only points cannot be optimal

If the rank-one factors are all coordinate unit vectors, the tangent at a triple `(i,j,k)` spans only cells differing from that triple in at most one coordinate. Let `r=ceil(7m²/(2m+5))`. In some first-coordinate slice `i`, there are at most `t=floor(r/7)` of the `r` centers. Hence its selected `j`-rows and selected `k`-columns have at most `t` values each, leaving at least `(m-t)²` cells not covered by either type of line. They can only be covered by centers projected to their exact `(j,k)`, of which there are at most `r`. Necessary: `(m-floor(r/7))² <= r`. But this is **false for all m>=7**: direct integer checks m=7..13; for m>=14, `r<7m/2` and `(m-floor(r/7))²>m²/4>=7m/2>r`. Therefore no *pure coordinate-center tangent witness* can span at the expected `r` for any m>=7. This does not rule out non-coordinate integral witnesses (which the modular certificates exhibit).

## Proof status / pointers

* Upstream Friedland reduction PR: https://github.com/lefttosolve2/open-math-agents/pull/169348. Exact open H1: the bounded integral formula in that one file; H2 other first dimensions remains open.
* Recovered **conditional** same-source formal closure: `source/other_math/recovered_git/seven_family/diagnostics/SevenSquareFamilyClosure.lean` within `math_submission_20261201.zip`; the historical job reported its 12-premise theorem kernel-accepted, **not** the unconditionally specialized conclusion.
* Recovery manuscript with 12 precise inputs and original successful logs: `papers/SEVEN_SLICE_CERTIFICATE_SUBMISSION.md` in the same archive.
* Original border and growth definitions: `source/other_math/upstream/reductions/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.lean` in that archive.
* Original GF(2)/GF(11)/GF(3) scripts from the previous research were re-run without editing their mathematical core. All locally generated replay logs are included. `independent_borders.py` is a new alternative elimination check on the transposed actual matrices.
* The 7..22 deterministic modular certificates use **exact factors and exact finite-field Gaussian elimination**, not real floating-point rank. No full original Friedland conjecture or other first dimension is proved here.

## New unconditional infinite subfamily of the OTHER (a != 7) child: all 3×even×even

The separate report `THEOREM_A3_ALL_EVEN.md` gives a complete, **paper-level mathematical proof** for **every** admissible `a=3, m even >=4` instance of PR #169348 **H2** (the other-first-axes child). This is not merely a finite modular experiment. It constructs three rank-one points per 2-dimensional diagonal block and proves a simultaneous full-rank specialization for all finitely many blocks through the product of explicitly nonzero 12×12 determinant polynomials. It then bounds all integer factor coordinates by exactly the submitted `Fin(2*(3*m*m)+1)` parameter via total-degree ≤2*(3*m*m).

The four explicit **integer** 12×12 determinants are `-279936`, `70150212`, `-231336`, `5552064`, with mod 101 residues `36,56,55,94`. The displayed 3×2×2 factors have coordinates 0..3. Two independent implementations agree: `three_block_certificate.py` computes modular pivots, `verify_three_blocks_exact.py` computes integer determinants with SymPy, and a **third** implementation `verify_three_blocks_stdlib.py` uses fraction-free Bareiss elimination with Python's standard library only. Every integer determinant was reproduced exactly. This mathematical result does not assert novel literature priority. Formal Lean integration has not yet been completed.

`check_other_axes.py` tests fifteen additional admissible `a != 7` finite formats using the exact tangent coefficients over GF(101). Verified full-rank cases include `3×4`, `3×6`, `3×8`; `4×4`, `4×5`, `4×6`, `4×8`; `8×8`, `8×9`, `8×10`; `9×9`, `9×10`; `10×10`, `11×11`, `12×12`. This is independent computational evidence only; unlike the a=3-even family it **does not prove** any general infinite family for those other first dimensions.

The a=3 theorem and evidence were saved to the user's fork research branch at [THEOREM.md](https://github.com/miracleyacchi-lab/open-math-agents/blob/research/math-results-submission-20261201/diagnostics/friedland-h2-a3-even-20261201/THEOREM.md), with exact file-content readback. They are not included in either open official one-file PR and are not an official CI acceptance. No complete original Friedland conjecture is claimed.

## Important obstruction to naively extending the block proof to a=4

`A4_BLOCK_OBSTRUCTION.md` proves a uniform impossibility for the **same diagonal 2x2 block-aligned construction** when `a=4` and `m=2s>=4`: offdiagonal 16-dimensional output blocks require `r_b+r_c>=8` terms across each pair of coordinate blocks, forcing `r>=4s`, but the conjectured optimal rank is `4s-1`. It is a restriction on one construction type only, not a counterexample to the conjecture. Consequently a=4 will require cross-block-supported points or a different gluing argument. The finite cases a=4 and m=4,5,6,8 passed independent modular tangent tests.
