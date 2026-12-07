# Independent review of efficient detectors and the next uniform tail

2026-12-08 JST. Reviewer: `literature_audit`.
This is a paper-level mathematical review. It is not a Lean-kernel verification or an assertion that the original Friedland parent is closed.

## 1. Reviewed geometric chain

The efficient detector argument in `../root/EFFICIENT_THREE_ROW_GADGET.md` and
`../core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` passes independent review.
The geometry agent separately reconstructed the exact fixed matrices and their rational certificate. This review checks the logical passage from that certificate to arbitrary exponents, arbitrary allowed numbers of slices, all finite lower ideals, and shared actual mixed marks.

The two-mark, five-slice homogeneous matrix has rank five. Its three residual rows act on the three-dimensional first-mark annihilator by M_n. The displayed exponential determinant and its domination argument prove invertibility for every integer n>=1, rather than only the checked sample exponents.

The three possible first-index multiplicity patterns exhaust every set of three distinct cells. Distinct first indices have independently selectable images under M_n. Two repeated first indices use two distinct powers of2 and the independent columns V_1,V_2. Three repeated first indices use the independent columns V_1,V_3,V_4 and the nonsingular power matrix on bases1,3,4. The last nonsingularity also has an elementary proof from Rolle's theorem applied to a three-term generalized polynomial. Hence each local minor is a nonzero polynomial in the actual first-covector components.

The slice decomposition has the stated nonnegative integral counts. Its first-axis dimension gate `5G<=3N` gives `dim ker X>=G`. The homogeneous rank and the two stacked ranks `rank[X;XD^j]=2k`, j=1,2, hold on every block and their direct sum.

In the nonoverflow range, independent scale variables give distinct column weights. The lexicographically largest exponent vector of a selected determinant has a unique allocation of columns to row groups. Its coefficient is a product of nonzero local minor polynomials in independent component variables. It cannot cancel with another allocation. Full independence of the named first covectors is another nonempty open and meets this determinant open. The scale substitution establishes polynomial nonidentity; it does not assert arbitrary independent Schur rows.

## 2. The full-surplus nu3 lift

Both transversality incidence arguments are valid with the algebraic bilinear row/column pairing.

For a d-plane W in `K=ker X`, failure of `W intersect D^jW=0` gives a nonzero v with v,D^jv in W. There is no eigenline of D^j in K because X has no zero column. The possible v-lines have dimension `N-2k-1`, and containing their two-plane has Grassmann codimension `2(N-k-d)`. The excess is exactly `2d-N-1<0` under `2d<=N`.

For rows Y in `W^perp`, a common null column of `[Y;YD^j]` imposes either one or two independent conditions per row. The rank-zero case is excluded by transversality. The projective rank-one locus has dimension at most d: away from eigenvalues this follows by solving `(D^j-lambda I)v in W`; at an eigenvalue the one-dimensional kernel gives the same bound, and the case v in W is included separately. The two bad-incidence excesses are therefore `d-N/2<0` and -1. Projective projection makes the bad loci closed. The j=1 and j=2 complements meet in the same irreducible row space.

The lift uses `N=a-5`, `d=gamma-1`, one special five-slice nu3 scalar block, and the ordinary efficient blocks. Its `N/2` E-only marks kill exactly2N E-strip variables through `[Y;YD]` and `[Y;YD^2]`. They have no star-strip entries and no right side on the reserved test tensors. The point count is exactly `(3a+gamma)/4`, and the homogeneous rank is3a; no residual row is lost.

The two first-index cases in the lift must remain distinct:

- If q<=d first indices are active, the incidence space of independent q-vectors contained in W dominates both their frame space and `Gr(d,K)`. The nonzero detector open therefore meets both transverse-W opens. Laplace expansion in the special scale has distinct powers and nonzero ordinary coefficients.
- If q=gamma, the ideal is the pure first-axis ideal. The ordinary map at its one exponent is onto by the block certificates. A generic d-plane W maps isomorphically onto its d-dimensional target, and this open meets the transversality opens. The special line supplies the last detector row.

The d=0 case is correctly included. These arguments establish the full-gamma conclusion in the stated degree range, not merely detection of one tensor at a time.

## 3. Fixed factors and the two distinct core regimes

The first-factor basis change transporting a constructed independent reserve to a fixed abstract reserve transports all actual marked first vectors and pure first vectors together. Each ideal therefore supplies a nonzero augmented minor on the same restricted mixed-factor parameter space. Independent pure-block variables may depend on the ideal. The finitely many projected detector opens contain nonempty opens of common mixed tuples and meet the applicable core-rank open.

The expected-core criterion in core Section6.1 is the correct input for the main asymptotic-tail result. With `p=a-gamma`, `b=h-gamma`, and

\[
T=\max\left(2,\left\lceil\frac{2k}{p}\right\rceil\right),
\qquad T\le b,\quad b^2-k\ge T(b-1),
\]

the exact pair formulas are untruncated, including own counts zero and one. Their sum gives the central expected tangent rank. The same inequalities imply the pair-product capacities, so the tensor-sector identity gives
`dim K_core=Z=ah^2-k(a+2h-2)`.

The saturated-core formula is a separate sufficient regime. Under `k>=b^2` and `k<=pb`, the first arms fill `A tensor B0 tensor C0`; the two remaining sectors have dimensions `rho*k` each. Thus
`dim K_core=rho[a(h+b)-2k]`.
This statement does not require independent individual marked first vectors.

On either actual fixed core, the inherited Borel argument and original cross-head reconstruction give the stated restricted residual. A positive residual in a restricted family is not automatically the exact unrestricted generic corank. The core note preserves that distinction. A zero residual does provide the original full-span certificate.

## 4. Obstruction and conditional near-square reductions

The all-h calculation in `../arithmetic/EQUAL_RESERVE_CORE_OBSTRUCTION.md` has been reviewed independently. The critical surplus is independent of h, and every sector with at least two unused factors lies in the actual core. Its dimension yields the necessary inequality

\[
m\ge(2a+1)\gamma+(4\gamma+1)b.
\]

The odd- and even-width ceiling tables, the minimum b from parity, and the remaining one-dimensional-long-support calculation establish the stated equal-reserve obstruction for all ordered widths `m<=a^2`. Increasing h does not circumvent it. This is an obstruction to that specific reserved head/core family, not a defective tensor-format theorem.

The boundary `a=1 mod8,m=a^2+1` and the smaller-reserve cases in
`../arithmetic/SMALLER_RESERVE_POSITIVE_REDUCTION.md` are correctly described as conditional detector reductions. Their exact core and slack calculations do not prove the missing joint detector minors. The efficient proof reviewed above retains its interpolation degree hypothesis and must not be extended to those boundary cases without a further argument.

## 5. Separate interpolation findings and limits

The two notes in this folder give exact future inputs, without being used to enlarge the present detector theorem:

- `RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md` proves the actual remainder functional and the first two overflow corrections, a controlled normalization lemma when a marked leaf is omitted, and the exceptional star-column correction. Its unproved step is the simultaneous determinant after overflow or on an entire exceptional fork face.
- `EVEN_TAIL_DIVIDED_DIFFERENCE_LEMMA.md` gives an alternate exact radial functional with strictly signed divided-difference responses. It also records its changed homogeneous system and the failure of the old star-only marks when `2k<a`. It is not presented as a Schur-rank theorem.

The mixed core-tail terms remain part of every actual map. The exceptional star tensor provides a concrete check: its row4 radial term is canceled by its row4 core-tail correction, leaving only the row3 term. Ignoring that cancellation would give an incorrect future detector model.

## 6. Integrated threshold and exact original quantifiers

I subsequently read the complete integrated `../PROOF.md` and
`../arithmetic/COEFFICIENT_ONE_TAIL.md`. The combined mathematical chain passes this independent review, including its main range of every odd a>=17.

The two core-root expressions are obtained from the correct inequalities

\[
8b^2-14b+17-3a\ge0\quad(\nu=1),
\qquad
8b^2-30b+31-7a\ge0\quad(\nu=3).
\]

The accompanying lower bounds b>=3 and b>=4 imply the interpolation degree gate. For a>=17 the cap intervals contain the appropriate positive residue one or three; the displayed quadratic evaluations prove this uniformly. Decreasing the surplus by four increases the core margin and preserves every detector condition.

For each width parity the critical surplus is the least member of its residue class at least `C_a/(a+2m-2)`. The definition of M_nu is precisely the first width of that parity where this surplus is at most the proved cap Gamma_nu. Every subsequent width therefore uses an allowed current surplus, rather than extending a fixed mixed count past a ceiling change. Taking `M=max(M_1,M_3)` covers both parities directly.

The expansions

\[
\Gamma_1=a/2-\sqrt{3a/8}+O(1),\qquad
\Gamma_3=a/2-\sqrt{7a/8}+O(1)
\]

give

\[
M(a)=a^2+\sqrt{7/2}\,a^{3/2}+O(a).
\]

The simpler sufficient bound `a^2+4a ceil(sqrt(a))+4a` for odd a>=101 also has a symbolic proof. Its expanded margin is bounded below by
`a(19a-1789)+4u+26>0`, where `u=ceil(sqrt(a))`. This forces the current surplus below the degree and exact-core gates for either parity. No bounded scan is used to infer this uniform inequality.

The optional width-one improvement in the arithmetic note is correctly separate from the direct theorem. It uses the smaller cap G and the opposite available surplus G+2, has a positive inherited border budget, and switches to the direct companion at the strict ceiling endpoint. The reverse orientation correctly changes the block index from q to q+1. Its use does not enlarge the hypotheses of the main direct result.

Finally, the original Jacobian has entries of degree two in the actual marked factors. A nonzero N-by-N minor, N=am^2, has individual degrees at most2N. It is nonzero somewhere on the product grid `{0,...,2N}`. This gives exactly the parent's fixed `Fin(2am^2+1)` factors before the arbitrary tensor is quantified; only the later linear preimages depend on that tensor. The original matrix is used at this last step, so no denominator from radial or Schur elimination changes the bound or the order of quantifiers.

Dominance of the rank-r parametrization and the dimension bound for r-1 summands give generic rank exactly `r=R_a(m)`. The proof does not claim this rank for every tensor or confuse the tangent expansion with a nonlinear decomposition.

## 7. Final status and scope

No substantive gap remains in the reviewed combined proof. The corrected additive core-deficiency inequality, the explicit bilinear pairing in the incidence lemmas, and the fixed-reserve normalization are all included in the reviewed versions.

The original parent remains OPEN, as does its full geometric Lean formalization. The threshold is a sufficient result with the stated remainder term. The equal-reserve obstruction below a^2, the conditional smaller-reserve reductions, and the unproved simultaneous overflow determinants are retained explicitly. Neither the main result nor the exploratory interpolation notes claim a global literature-priority determination.

The exact fixed-size gadget was independently replayed by the geometry agent. The present review did not repeat the full literal or arithmetic test suites; the uniform conclusions above follow from the stated symbolic arguments. No new external literature search was used in this final pass.

## Frozen reviewed snapshots

SHA-256 digests, relative to the bundle root:

| File | SHA-256 |
|---|---|
| `PROOF.md` | `8225bc8e69b0a6a5b2ed86fd9c7f2c37a740afbbfe8e4a880d4b88c16e6d79af` |
| `root/EFFICIENT_THREE_ROW_GADGET.md` | `ab0adec360c14a85547de54497b9325dc8d14fee2a1fc2371d7afc4b484335c8` |
| `core/EFFICIENT_STAR_AND_FULL_NU3_DETECTORS.md` | `2effd3cd29ca44f8fef5c39f70ff639d5369d3a1d65a7aa0fe0d8f8039552f57` |
| `core/EFFICIENT_STAR_FIXED_CERTIFICATE.json` | `ffb3f452c8ac965d673a0baa44fd22fff5809a796e8246b17b0f9e501e542866` |
| `arithmetic/COEFFICIENT_ONE_TAIL.md` | `deb0e30c91bfb2f4d66ad74ccdcc589894478179a8978255a8e96fe86dacbbc5` |
| `arithmetic/EQUAL_RESERVE_CORE_OBSTRUCTION.md` | `2e0b56f122e0bf721e492b26aa77eb5ba88190679a9ac172b333fe165e0702e1` |
| `arithmetic/SMALLER_RESERVE_POSITIVE_REDUCTION.md` | `e9692c1496c42decb22f7279531adbdce0129fd55ebca39a6cd4bbc46723c0e3` |
| `sources/ASSIGNED_PARENT_CONTEXT.lean` | `93e0d7f48cf6cade05e5e7b0f1deb5df604fd31a25dabc2a75af9755299b525b` |
| `sources/UNIFORM_INTERPOLATION_IDENTITY.md` | `88da86967d7bc704a670eb6894f685a0e5c593d5861a63b9840687f2ce774bf5` |
| `interpolation/RADIAL_OVERFLOW_AND_FORK_NORMALIZATION.md` | `34ad67530cb9eff9b01acab3a1bcbb679100ca8e6ea5a8a801f5d5c53ec46d1b` |
| `interpolation/EVEN_TAIL_DIVIDED_DIFFERENCE_LEMMA.md` | `2ee6190c69bf72692b38435cd20ed6d910269513e6a2278fa5a8c2f91ccbe766` |
