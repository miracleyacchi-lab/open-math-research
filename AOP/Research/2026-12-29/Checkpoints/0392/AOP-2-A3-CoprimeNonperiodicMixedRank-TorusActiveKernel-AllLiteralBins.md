# Actual gcd-one a3 unequal mixed seam: nonperiodic torus kernel and complete literal allocation

30 December 2026 JST. New full expected-rank theorem within exact arithmetic gates. It is genuinely nonperiodic (no bound on primitive R'=R), uses unrestricted cyclic-convolution structural matching, and includes ALL actual source and target literal constraints through a finite-left reduction. It requires global all-target literal freedom by the rotating-source degree theorem and enough target labels for exact bin layout. No inference to all unequal ratios.

## 1. Scope and inherited exact data

Take the same actual mixed a3 Gale setup as `AOP-2-A3-IntegerResidualSpacing-ActualAllLiteralFourierMixedRank.md`:
    b,c<=r<=2b,2c; p0=r-b=ku+h, u=2b-r, k>=1,0<h<u;
    q0=r-c, v=2c-r; kq0<v<(k+1)q0; Δ=v-kq0;
    q0=NΔ+R, N>=1,0<R<Δ; s=Δ-R;
    z=u-h=h(N-1)+m, 1<=m<=h.
Put ℓ0=2k+1, ℓ1=2k+3, P=k+1,L=P+2,
    D0=(L-1)N+1, D1=D0+L-1,
    r=ℓ0 z+ℓ1 h=D0s+D1R.
Let
    k0=floor(s/R), S=s-k0 R>0, H0=h-m-k0 m>=0,
    p=min(R,ceil(R/S)+1),
    B0=k(3P-1), D=ℓ1((N+1)B0+P).
Impose
    gcd(R,S)=1, S>=ℓ1, p<=D0,
    z>=m(ℓ1+k0+p), z>=m(ℓ1-1)+D, z>D,
    r>ℓ0+ℓ1.

If H0 R>=m S, no further literal allocation gate needed (derivative W injection below suffices). Otherwise set
    m_A=ceil(H0 R/S) <=m,    d_A=m_A S-H0 R,  t=m-m_A,
where H0=0 means m_A=d_A=0. Then 0<=d_A<S. If H0 R<m S, additionally require
    hℓ1 >= d_A+(t+2)ℓ1.
This conservative label budget pays all bin boundary fillers. Under these hypotheses the literal actual expected tangent rank at r is obtained, in both signs, as proved below. Exact critical r is not required for the theorem (but must be checked to claim a critical AOP consequence).

We choose physical groups with their free label FIRST and all pivot pairs adjacent and consecutive. Unlike the initial rotating-source theorem's convenient arc arrangement, source groups may be interspersed with target groups. Every source group is still a distinct rotation of one canonical contiguous root block; the rational independence/degree proof uses only this, the orientation, and distinct rotations, not global adjacency between different sources. Thus the exact all-target literal freedom theorem applies to this layout unchanged. Fourier chain order is chosen separately.

## 2. Exact base rows and arbitrary active W map

Use the established actual generic short W kernel and long W coker, dimensions m and h-m. Choose k0 base extra Q poles with independent left maps into k0 disjoint m-dimensional output blocks (H0>=0). They consume k0 m R full W rows and divide each short-segment coefficient polynomial by their common F_base(X) (monic degree k0). Choose chain order with k0+1 short chains following selected long indices
    J={j_n=floor(nR/S):0<=n<S},
and k0 short chains elsewhere. Exactly S segment vectors remain. The physical coefficient vector evaluated at label t_i=ω^i has the form
    F(t_i)=F_base(t_i^{-D0}) Σ_{n=0}^{S-1} a_n t_i^{-E_n},
where E_n=e_{j_n}+D1 is its first short-chain start. All E_n are distinct modulo r, and the first scalar factor is nonzero by generic base pole choice. Left vectors a_n initially in C^m.

For p remaining extra poles, the exact weighted-cycle right specialization (same q=ξ_l^{D0}, distinct u_l=ξ_l^{G0}, G0=D1+k0D0) gives arbitrary H0-by-m matrix polynomial P(τ), degree<=p-1, multiplying polynomial support J modulo τ^R−q^S, with the exact weighted eigenrow and invertible common output transformations. By the previous cyclic convolution determinant + Hall theorem, for this mechanical J and p the generic rank of the remaining W map is min(H0R,mS), and likewise for any chosen first d input coordinate columns in place of m (same right support, same proof).

If H0R>=mS, choose W injective on all residual a_n. This already kills the entire W+literal residual, proving full column rank by the inherited nested Schur argument. Assume henceforth H0R<mS.

Restrict the derivative W map to the first m_A chosen left coordinates, zero on the t others. Generic P on these active columns has full row rank H0R, and, if m_A>0, its restriction to the first m_A−1 coordinates is injective since (m_A−1)S<H0R. Both properties hold on a common nonempty open by the convolution theorem. Therefore active W-kernel has dimension d_A, and its projection π to the LAST active scalar coefficient sequence C^S is INJECTIVE: a kernel vector vanishing on the last coordinate lies in the earlier injective restriction. Denote the d_A-dimensional projected subspace by K⊆C^S. The entire W-derivative kernel is this active kernel direct sum t untouched scalar sequence spaces C^S. If m_A=0 or d_A=0, the active literal task is empty.

## 3. Exact torus deformation handles any d_A consecutive physical evaluations

Suppose d_A>0. The weighted cycle eigenrow at selected long site j_n is
    f_τ(j_n)=τ^{j_n}/q^n,    τ^R=q^S,
since there are n preceding selected sites. Vary a nonzero complex parameter λ and replace
    q' = q λ^R,   τ'=τ λ^S,    P'(X)=P(λ^{-S}X).
Then τ' runs through the new eigenvalues τ'^R=(q')^S. The polynomial coefficient freedom still realizes P', and P'(τ')=P(τ). The exact input eigenrow multiplier is
    f_{τ'}(j_n)=f_τ(j_n) λ^{D_n},   D_n=S j_n−R n.
Other common pole/reciprocal/output scalar factors are invertible and may be absorbed into coefficients; base segment coefficients contribute the same nonzero F_base value at all the new common-q poles. The physical input coordinates a_n are unchanged except for this explicit diagonal multiplier. Thus the active W-kernel at deformed q' is precisely the old kernel with each segment coefficient multiplied by λ^{-D_n}, and its scalar projection is diag(λ^{-D_n}) K. The old full-row and earlier-column injective properties are preserved by the invertible input scaling. Choose λ avoiding the finitely many forbidden common-q values and poles (actual generic independent pole lifting is taken later).

Since j_n=floor(nR/S),
    D_n=-(Rn mod S).
Under gcd(R,S)=1 these S integer weights are DISTINCT. Take ANY prescribed interval I of d_A consecutive physical root labels. Its scalar evaluation matrix V_I on exponents E_n has a nonzero determinant on EVERY d_A-column subset, by ordinary Vandermonde on distinct bases ω^{-E_n} (nonzero first-row scalars). The divided base factors are common row scalars, nonzero. For any basis matrix K_0 of the projected subspace K,
    det(V_I diag(λ^{-D_n}) K_0)
is a Laurent polynomial in λ. Expand by Cauchy–Binet. Nonzero K_0 row-minors define the vector-matroid bases on the segment indices. With individually distinct weights −D_n there is a UNIQUE maximum-weight basis (standard greedy matroid theorem; equivalently exchange a highest-weight element in the symmetric difference of two proposed maximizers). Every such column choice has nonzero V_I minor. Thus the largest-exponent Laurent term occurs exactly once, with nonzero coefficient. The determinant is not identically zero. Choose a finite generic λ for which it is nonzero. This proves that the active kernel can be killed, or tested with full d_A independent rows, by EXACTLY d_A consecutive literal evaluations on its last active coordinate. No generic arbitrary Fourier-subset assertion, no wasted S−d_A rows. This is the essential nonperiodic step.

## 4. Exact physical group layout and literal bins

There are ℓ0 z source labels in indivisible contiguous source groups of size ℓ0, and ℓ1 h target labels in groups of size ℓ1. All target forms may be independently arbitrary on ALL their labels by the actual rotating-source theorem from §1. Therefore a target group may straddle boundaries of the literal intervals without tying its rows. A source group must not straddle a chosen inactive bin boundary (unless ignored entirely in a column-full witness).

First place target groups consecutively from the start until d_A target labels have occurred. Their first d_A labels are the active interval I of §3. Any last-group spill (<ℓ1) is the beginning of the next interval. Take t further bins, each of capacity S. If r−d_A<=t S (row-full), allocate every remaining physical label, with possibly one final partial bin and subsequent empty bins. If r−d_A>=t S (column-full), fill t bins of exactly S and place remaining groups/labels afterward (their rows need not be used).

Here is an explicit contiguous-layout algorithm. Place whole source groups in the current bin as long as at least ℓ0 positions remain. If there is a positive remainder <ℓ0 and some source group remains, place a whole target group; since ℓ1>=ℓ0 it crosses or exactly reaches the boundary, and any spill starts the next bin. If a bin completes exactly, start the next. At the active boundary a target spill is handled identically. Once all sources are exhausted, place remaining target groups consecutively, filling as many bins as needed. In column-full orientation stop counting bins after t are filled and append remaining physical groups (any target spill is already contiguous); unused source groups can be ignored in the selected rank witness. This algorithm is feasible: S>=ℓ1>=ℓ0, and before source exhaustion only the active initial target segment plus at most one additional target group per bin boundary have been needed. At most d_A+ℓ1+tℓ1 target labels are consumed in these boundary groups. The strict spare allowed by hℓ1>=d_A+(t+2)ℓ1 ensures another whole target group can always be placed whenever a bin remainder needs one and sources remain. After sources exhausted, total remaining label count itself guarantees enough labels to fill the required bins in the chosen orientation. If t=0, this gate gives sufficient target labels for the active interval, and column-full rank uses only that interval. All groups are actual distinct contiguous blocks in one physical r-th root ordering, source free FIRST as required. The Fourier chain order and its E_n do not depend on this physical block ordering.

At a source group inside an inactive bin j, specialize its common coordinate row ℓ'_s to the j-th inactive coordinate covector (up to arbitrary nonzero scalar); every source literal row in that group is then exactly evaluation of that same scalar sequence at the corresponding physical label, times nonzero prior α/base scalar factors. At each target label of that bin choose the literal row to be the same coordinate covector evaluation. At the active interval choose target forms equal to projection onto the last active coordinate. At unused groups in a column-full witness choose arbitrary rows; no effect on selected minor.

This specialization of the coordinate matrix ℓ' may fail full m rank, but is used ONLY as a nonzero polynomial rank-minor witness in the product with arbitrary target literal arrays and arbitrary W maps. Their actual joint freedom is valid on the dense generic full-rank ℓ' open, not claimed at the specialization. The nonzero-rank open extends and intersects that generic open, as detailed below.

For each inactive bin j, its chosen labels are consecutive physical roots, and the scalar exponents E_n are pairwise distinct modulo r. Thus the evaluation rows on its whole independent C^S sequence have exact rank number of rows (<=S), or S when its bin is full. Its sources are all included or ignored according to the orientation. Different bins and the active kernel use disjoint left input subspaces in this witness. The active interval has exactly d_A independent evaluations by §3. Consequently the rank of ALL the literal rows on the W-derivative kernel is
    min(r, d_A+tS).
For row-full every physical literal label was counted, none lost. For column-full all remaining input variables are killed by the chosen full bins and active interval. Adding the W derivative rank yields exactly min((h-m)R+r,m s) on the original W-kernel after the k0 base rows as required.

## 5. Exact actual lifting and signed Schur

The entire construction gives a nonzero maximal stacked-rank minor in the independent left-channel, target-literal-array, source-coordinate and pole parameter product. The only nongeneric choices (equal-q poles, active-vs-inactive W coefficients and potentially non-full coordinate matrix) are rank witnesses there. A nonzero minor persists on the full irreducible parameter space. The earlier actual W-kernel dominance gives generic full coordinate matrix ℓ' up to arbitrary basis; the all-target rotating-source theorem gives arbitrary FULL target literal arrays jointly for this physical block ordering (distinct source rotations, each contiguous). Its degree gates are precisely those in §1. The private-source-pole extra-Q theorem gives independent k0+p left channels on the exact kernel preserving these literal arrays, since its budget z>=m(ℓ1+k0+p) holds. These are common nonempty rank opens, so they intersect the witness rank-open in generic independent finite extra poles, not on a closed singular-pole locus. Realize the chosen actual target arrays, then chosen left maps by the additional pure increment in the literal kernel. Scale that addition to dominate the fixed Q derivative background without changing any baseline literal map. All source/target local-rank charts, nonzero α denominators and true physical factor conditions from the inherited argument remain on their common opens.

As in the earlier all-literal theorem, if the stacked map is column-full, W derivative is injective on the combined baseline literal-free kernel; if row-full, the baseline literal map is onto and W derivative onto its W-only cokernel after that restriction. Short source L+own-literal rank holds since s>=S>=ℓ1, long L injectivity holds as before. Exact successive actual Q perturbation, free-X perturbation and conic Gale Schur therefore yield expected original affine tangent-space dimension min(3bc,r(b+c+1)) at the literal r, both signs.

## 6. Limits

The gcd=1 gate makes the torus weights distinctly ordered; it is NOT asserted for repeated weights when gcd(R,S)>1. The p-channel budget, target full-array degree budget and finite target-label allocation budget are genuine. H0R≥mS case does not need the literal gates in principle but was kept within this theorem's uniform assumptions. This proves a genuine nonperiodic mixed-seam family, not arbitrary a3 rectangles or all critical ranks. No finite parameter rank scans were used.
