# Room-one ternary two-extra final rotation via reflexive polynomial quotient modules

Status: new mathematical proof, independent audit requested. This replaces both old cubic common-divisor size gates by much weaker coefficient-count gates. In particular it closes the explicit infinite primitive all-ternary room-one family from AOP-AllFactors-TernaryAxis-TwoExtra-Primitive-RoomOne-Obstruction.md, for which the old strengthened divisor gate failed. All other prerequisites (genuine cubic genericity, actual two-radial/skew formulas, critical-root selection gate B) are kept. This is not a proof of all AOP formats.

## 1. Setting and sufficient coefficient inequalities

Use the genuine ternary two-extra setup and notation of Uniform-LeadingRank, OneRadial-MixedJet, and FinalRotation-Saturation. Thus other Segre projective sum L, product M, largest block h; q=M−γ−t(L+3)−2, r=q+2, k=L−r≥1, R=3q−2L≥1. Keep h≤min(L/4,k), M≥(L+2)^5, t≥e3, lower critical R<L+3, at least nine nontrivial other factors, L≥20. In particular r−2k=R+6 and 3k=L−R−6. Both Q (r mixed quadrics) and C (r mixed cubics) are genuinely jointly general in the first actual slice, and the linear blocks' actual K2,K3 and H2,H3 may correlate arbitrarily with them. Let H2dim=Σ n_i n_j, H3dim=Σ n_i n_j n_l and b_d=binom(L+d−1,d), b_0=1 (the full degree-d forms in L variables).

For α=0,1 set m_α=r−k−1−α. The new sufficient count gates are
m_α H3dim > 2kr+Lr+r H2dim+L+αr + (k+1)b_2+L + max_{d=1,2,3}(b_d+m_α b_{3−d}).     (C_α)
These explicit integer inequalities replace both (A) divisor-size gates of TwoRadial-Divisor and FinalRotation-Saturation. Keep the latter's critical-root gate (B):
P0=2kr+Lr+r H2dim,
N0=2kr+floor(P0/(r−k−2))+1,
binom(r,3)−(binom(L+2,3)−H3dim)≥N0+1.
Then the true lower rank s=3t+2 is independent modulo the common pure-direction base, and the grouped upper s+1 fills by t+1 independent Y tangents in each slice; all ranks of this mixed state are expected.

## 2. Refined uniform polar rank, including positive room one

The previous uniform rank bound dQ_x≥2k+4 strengthens to dQ_x≥2k+5 for every nonzero x when R≥1. The full mixed quadratic monomial differential at x has rank e(x)=L for support on ≥3 original blocks, L−1 for support exactly2, L−n_i for support exactly one block i (as previously proved). For fixed x, general Q restricts to arbitrary rows on that e(x)-dimensional differential image. The codimension of the bad determinantal condition rank≤2k+4 is therefore
(r−2k−4)(e(x)−2k−4)=(R+2)(e(x)−2k−4).
For support≥3, this is ≥3·(L+2)/3=L+2>L−1. For support exactly2 it is ≥3·(L−1)/3=L−1>2h−1, where the latter bounds the dimension of each projective two-block support stratum. For support one it is ≥L+2−3n_i≥L+2−3h>h−1. The strict inequalities use h≤L/4. Thus each projective bad incidence has too small dimension and a generic Q satisfies the uniform bound. Positivity of all determinantal factors follows from the same estimates. All affine Q fibers still have dimension≤k. This refinement matters: the two-block support stratum must not be estimated by L−1 when R=1.

## 3. Fixed-v linear/quadratic column rank drops only in codimension at least three, even with one fixed radial

Fix any k-planes K2,K3, possibly correlated with Q. Define
F_v=H_Q(v)K2+C Q(v), 
E(v,w)=F_v+H_Q(w)K3+span(P_Q(v,w),Q(w)).
Here H_Q(v)x=P_Q(v,x) is the polar, not one of the true linear-block quadratic coefficient tuples. Fix any v such that dim F_v=k+1 and v∉K3. These conditions hold at generic v by the leading no-polar theorem and avoidance of a proper k-plane.

Modulo F_v the remaining k+1 linear columns H_Q(w)K3, P_Q(v,w), and one quadratic Q(w) are generically independent. For a nontrivial projective relation its equation is
P_Q(w,k3+a v)+b Q(w)∈F_v.
If b≠0 rescale to one and complete square; each fixed (k3,a) has solution dimension ≤k+dim F_v=2k+1 (all affine Q fibers≤k), with k+1 parameters. Full incidence dimension≤3k+2=L−R−4≤L−5. If b=0, the polar vector k3+a v is nonzero; rank modulo F_v≥2k+5−(k+1)=k+4. Projective parameters dimension k, so incidence dimension≤L−k−4+k=L−4. Therefore the rank-drop locus has codim≥4 in w (and at deficiency δ≥1 dimension≤L−δ−3 by projective relation fibers). The same statement holds with v,w and K2,K3 exchanged.

Now take ANY fixed vector Z∈C^r outside F_v. Modulo F'_v=F_v+C Z, the same linear/quadratic generating columns fail rank only if the old E already fails or Z lies in E. The latter equation is
P_Q(w,k3+a v)+bQ(w) ∈ Z+F_v.
Here parameters are affine since the coefficient of Z is fixed one. If b≠0 complete the square after dividing by b. Its solution dimension at fixed parameters is≤2k+1, and parameter dimension k+2, giving total≤3k+3=L−R−3≤L−4. If b=0, (k3,a) cannot be zero because Z∉F_v, and k3+a v≠0; same rank≥k+4 modulo F_v, now affine parameter dimension k+1, yielding ≤L−3. Thus the linear/quadratic columns in this augmented constant quotient have rank-drop codim≥3. They are generically independent. No cubic divisor count or genericity of Z is needed. In the actual application Z will be the corrected radial R_v, known by the OneRadial proof to be outside F_v generically. These bounds hold for every eligible fixed v, arbitrary Z, arbitrary K2,K3.

## 4. Elementary graded reflexive quotient lemma

Let S=C[w_1,...,w_L]. Let A be an m×(k+2) polynomial column matrix with k+1 homogeneous linear columns and one homogeneous quadratic column, independent over Frac(S), whose rank-drop locus has codimension≥3. Then the graded exact sequence
0 → S(-1)^{k+1} ⊕ S(-2) --A→ S^m → Coker(A) →0
has reflexive cokernel.

Proof: S is a regular normal domain. At each prime of height≤2 some maximal minor is invertible, so the localized cokernel is free. At every prime of height≥3 the depth lemma applied to this length-one free resolution gives depth of the localized cokernel ≥height−1≥2. (The same bound follows from Auslander–Buchsbaum.) Hence every positive-height localization has positive depth, excluding torsion associated primes, so the cokernel is torsion-free. Its depth bounds give Serre S2. A finite torsion-free S2 module over the normal domain S is reflexive (or use the standard height-one localization intersection characterization). In particular it is the intersection of its height-one localizations inside its Frac(S) vector space. These are standard commutative-algebra statements for a polynomial ring; one may formalize the depth/localization argument separately.

Now let σ be the class of a homogeneous cubic vector in this cokernel. Suppose a homogeneous irreducible polynomial f of positive degree d defines a divisor of its vanishing on the A-full-rank open. At the height-one prime (f), the cokernel is free and σ vanishes modulo f, so σ/f belongs to that localization. At every other height-one prime f is a unit, so σ/f also belongs there. By reflexivity σ/f belongs globally to Coker(A). The grading is compatible with localization inside the homogeneous fraction module: f is homogeneous and σ is homogeneous, so its global quotient is homogeneous of degree3−d. To check this without a graded-fraction convention, write the finite homogeneous decomposition of its global element and multiply by f; torsion-freeness forces every degree other than 3−d to vanish. Coker(A) is generated by degree-zero vectors and has no negative graded components. Therefore if σ≠0, d≤3.

Moreover for d≤3 choose a homogeneous polynomial-vector lift V of degree3−d for σ/f. The original cubic vector has an exact global polynomial representation
σ_vector = f V + Σ_{i=1}^{k+1} A_i P_i + A_{k+2} a,
where P_i are homogeneous degree-two polynomials and a a homogeneous linear form. This follows from exactness of the graded sequence; no rational coefficients remain. If σ≡0, the same representation holds by taking f any nonzero linear form and V=0. This is the key strengthening over choosing one arbitrary residual row and counting possible common factors: for rank-drop codim≥3, a divisorial vanishing forces a genuine polynomial representation in all output coordinates.

## 5. Uniform cubic count eliminates the bad divisors even for room one

Fix generic Q in the preceding open. For α=0 use the constant quotient by F_v and the k+1 linear, one quadratic columns from §3, with dim output m_0=r−k−1. For α=1 additionally quotient by a fixed arbitrary Z∉F_v, dimension m_1=m_0−1. In either case §3 ensures the hypothesis of the reflexive module lemma. Test a corrected radial from the moving point w:
R_w(w)=C(w)−H_Q(w)s3(H3(w)),
where H3 is the actual quadratic coefficient tuple of that other linear block, and s3 a right inverse of B3. We permit H3 to be any r-tuple of allowed quadratic forms and s3 any L×r matrix, enlarging actual correlations. The same reasoning applies to R2(v) with roles exchanged.

For each fixed set of auxiliary data K2,K3,H3,s3,v and (if α=1) Z, the projection of the generic cubic tuple C to this constant quotient is an arbitrary m_α-tuple of mixed cubics, a surjective linear map of coefficient spaces. The other correction in R_w is a fixed cubic polynomial vector. Via the reflexive lemma, any divisorial radial failure on the rank-good open (including the identically zero class) forces its projected cubic vector into the set of representations
f V + Σ A_i P_i + A_{k+2} a
as above, d=deg f∈{1,2,3}. It suffices to allow *all* degree-d forms f, all degree-(3−d) vector forms V, and full quadratic/linear forms P_i,a. The dimension of this polynomial parameter image is at most
b_d + m_α b_{3−d} + (k+1)b_2 + L.
Intersecting that image (after adding the fixed correction) with the mixed-cubic subspace cannot increase its dimension. Thus for fixed aux data the bad coefficient locus in the full original C space has codimension≥m_α H3dim−[(k+1)b_2+L+max_d(b_d+m_α b_{3−d})]. This argument counts all coordinates of the constant quotient, not just the few residual rows after nonlinear pivot elimination.

Now vary the auxiliary data, whose total dimension is at most 2kr+Lr+r H2dim+L+αr. Here each K-plane has Grassmann dimension kr, v has L coordinates, and the arbitrary Z costs r only for α=1. Bases and projections are algebraic in finitely many Grassmann/quotient charts. The good-rank hypotheses of §3 define constructible conditions; even enlarging them to the entire chart in the polynomial-representation incidence is harmless to this upper dimension count. The polynomial representations with fixed bounded degrees form constructible images by elimination, so the dimension comparison and projection to C are valid. Gate (C_α) makes the union bad incidence have image closure strictly smaller than the cubic coefficient space. Thus the genuinely general C, jointly with Q, uniformly avoids the divisor failure for **all** correlated admissible auxiliary choices. One can include Q as another parameter in this count, since the same fiber codimension works for every Q in the generic polar-rank open; this yields a simultaneous generic Q,C open.

This eliminates every codimension-one failure component on the corresponding rank-good open, and the identically zero class. It is valid for α=0 and α=1 under the two stated inequalities. In particular when fixed v is generic and Z=R_v∉F_v, the final R_w augments the quotient columns generically and fails only in codim≥2.

## 6. Actual rank repairs follow from the earlier proofs with simpler rank-drop input

For clarity, retain the original OneRadial proof (no change to its true radial formula or critical corank-one argument), which gives R2(v)∉F_v and R3(w)∉F_w generically. Gate C_0 with fixed w and moving v yields the no-divisor assertion needed in the TwoRadial-Divisor intersection proof. Its older E rank-drop dimension bound is preserved and even strengthened by §2; the same height argument for the annihilators of E+R2 forces their generic-v intersection to equal F_w. Thus the two corrected radial vectors are independent modulo E at generic pairs, exactly as in that proof. No separate previous gate (A) remains.

For the last skew saturation proof, fix generic v. Modulo F'_v=F_v+C R2(v), the k+1 linear and one quadratic columns have rank-drop codim≥3 by §3; the new C_1 no-divisor result gives codim≥2 for any failure of the last cubic column R3(w) on their full-rank open. Hence the complete linear/quadratic/cubic column list is generically independent and its rank-drop has codim≥2. This proves precisely the input of FinalRotation-Saturation §4. The same UFD coefficient argument, applied to the exact genuine skew first-order J_v(w), shows it must be a constant linear combination of the k+1 linear maps modulo Hom(W,F'_v) if the final repair always fails. Its fixed-v specialization remains valid by previous §5 (or the strengthened bounds of §3). The critical corank-two simple-root selection, using gate B only, is unchanged: at the chosen v good, H_λ corank2, v∈ker H_λ, C_λ(v)=0, and the binary cubic has simple root v. Thus λ kills F'_v and H_Q(v) terms; pairing the specialized linear-map identity at a kernel direction w0 forces dC_λ,v(w0)=0 contrary to simplicity. The same true normalized skew derivative therefore supplies the last independent quotient column. This gives exact actual lower tangent rank, not just marginal jets. Upper grouped fullness and lower monotonicity yield all ranks as before.

## 7. Explicit room-one primitive all-ternary family now covered

In the earlier unresolved all-ternary room-one family take any odd prime p≥7 (no congruence on p required), n=(3^p−3)/4, D=(3^p−1)/2, X=(P²)^n, N=3^n. Fermat gives p|n, so s=(N−1)/D integral room1 with s≡2 mod3 and G=1. No same-sign first split. Take any vector dimension3 axis, L=D−3≥1090, h=2, M=3^(L/2), r=(2L+7)/3,k=(L−7)/3, R=1. All old size/critical-root gates except the obsolete divisor-size gate hold; verify new gates as follows.

H2dim=L²/2−L≤L²/2 and H3dim=L³/6−L²+4L/3≥L³/8 for L≥24. Since m_α≥L/3, left side of C_α is≥L⁴/24. For L≥1090 use r≤L,k≤L/3,m_α≤L, b_2≤L², b_3≤L³ and b_1=L:
- 2kr+Lr+rH2dim+L+αr ≤ L³/2+(5/3)L²+2L;
- (k+1)b_2+L ≤ (L/3+1)L²+L;
- max_d(b_d+m_α b_{3−d}) ≤ L³+L² (each d=1,2,3 checked from these bounds).
Their sum ≤(11/6)L³+(11/3)L²+3L < L⁴/24 at L≥1090. Thus both new coefficient gates hold. Gate B: P0≤L³/2+(5/3)L², r−k−2=(L+8)/3≥L/3, N0≤(13/6)L²+5L+1. Forbidden cubic dimension binom(L+2,3)−H3dim=(3/2)L²−L, so binom(r,3)−forbidden ≥(4/81)L³−(3/2)L²>N0+1. Genuine cubic size M≥(L+2)^5,t≥e3 is immediate by the exponential lower bound as before. There are many more than nine factors.

Therefore the new theorem, after independent audit, closes the last primitive rotation in these room-one formats, proving all ranks. This explicitly overcomes the previously recorded infinite room-one obstruction of the earlier divisor gate and of all eligible same-sign coordinate splits. It still leaves formats outside the jet size gates, c≥4 multi-shared sectors not reducible to these blocks, and the general AOP conjecture unresolved.


## Commutative algebra references for §4
Stacks Project, Lemma 10.72.6 (depth inequalities for short exact sequences), https://stacks.math.columbia.edu/tag/00LE ; and Lemma 15.24.18 (finite module over a Noetherian normal domain: reflexive iff torsion-free + S2 iff height-one intersection), https://stacks.math.columbia.edu/tag/0AVB . The regular-local polynomial depth input is the usual regular local ring Cohen–Macaulay theorem. No specialized algebraic geometry black box beyond these established algebra facts enters the new divisor argument.
