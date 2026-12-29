# Arbitrary dense-star upper rank from leading-sized nearest negative room, radial repairs, and projection

Status: proposed theorem, independent audit requested. General j=c−1 upper fill for every room below a nearest integer threshold of order −binom(j+1,2), rather than the weaker large-negative dual count. It uses only a subset of genuine radial corrections, not simultaneous skew relations. For j=2 this recovers the separately proved full upper range. Primitive upper rooms nearer zero than the threshold remain.

## 1. Exact near-threshold parameters

Fix j≥2,c=j+1, other chart dimension L, product M, largest block h, common pure-direction γ and t grouped marks. Let q=M−γ−t(L+c)−j≥0, r=q+j≤L, room R=cq−jL<0. Set S0=binom(j+1,2). Let R0 be the smallest room ≥−S0 that is congruent to L modulo c. Then R0=−S0+δ with 0≤δ≤j and R0<0. Restrict to actual R≤R0. Define q0=(R0+jL)/c (integer) and r0=q0+j. Assume L large enough that q0≥0,r0≤L and k0=L−r0≥0. For the auxiliary near-threshold problem write r=r0,k=k0,R=R0, so
r=jk+S0+δ,
L=(j+1)k+S0+δ.
Keep M≥(L+c)^5,t≥e3,h≤L/(j+2). For the abstract near-threshold estimates put f=max(k,h) and impose f+jk+S0+δ≤L (automatic when h≤k; otherwise a large-L bounded-block sufficient condition). The equality case f=k is exact by the preceding identity. We use generic Q,C tuples and arbitrary correlated surjections B_i/right inverses/quadratic jets as in the dense-star proof. For each a=0,...,δ−1 put
F_a=(j−1)k+S0−j+a, m_a=r−F_a.
Require the coefficient gate
m_a H3dim > F_a m_a+kr+(j−1)L+Lr+r H2dim+(k+j−1)b_2+L,      (UpRad_a)
where b_2=L(L+1)/2. No earlier divisorial coefficient term is needed, because only identically dependent new radial is ruled out.

## 2. Uniform and stratified polar ranks

For generic Q all affine fibers have dim≤f as before. Also every nonzero x has uniform rank dQ_x≥r−j. Indeed rank≤r−j−1 has determinantal first factor j+1=c. The second factor e(x)−r+j+1 is k+j+1 when support≥3, k+j at support2, k+j+1−n_i at support1. Their codimensions are L−R+c, L−R, and L−R+c−c n_i respectively, strictly exceeding the corresponding projective stratum dimensions L−1,2h−1,h−1. For support1 use n_i≤h≤L/(c+1). Positivity follows from these estimates.

We also need a more refined but elementary generic rank-stratum fact: for each rank deficiency d=1,...,j, the affine x≠0 locus rank dQ_x≤r−d has codimension≥d for generic Q. At support≥3, fixed-x codim d(k+d)≥d, so generic coefficient incidence gives the assertion. At support2 use the dimension bound 2h on that affine support stratum (or the determinantal fixed-x estimate when stronger), which itself has codim L−2h≥j under the stated size bounds (impose L−2h≥j if needed). Support1 has dimension≤h and hence codim≥j similarly. Thus union strata has codim≥d. Full-rank dQ_x is a nonempty generic open.

Fix arbitrary K-plane of dimension k and j−1 generic preceding velocities v_i. In projective parameters (k0,a_i), if some a_i≠0, the vector x=k0+Σ a_i v_i lands in the rank-deficiency d locus on a subset of parameter dimension at most k+j−2−d. To justify this for arbitrary K, work chart a_i=1 with (k0, other a) of dimension k+j−2. For each fixed parameters, varying that preceding velocity gives a surjective affine map to W_chart. Rank-deficiency locus codim≥d therefore cuts the incidence in preceding-velocity×parameter space by at least d. Fiber dimension over generic preceding velocities proves the claimed bound. This is uniform in every fixed K and Q in the open (generic preceding velocities may depend on them). If all a_i=0, only uniform rank≥r−j is used.

## 3. Full leading column independence at R0

The genuine star setup (j true extras with axes e0+e_i) has leading E=Σ_i H_Q(v_i)K_i+span(P_Q(v_i,v_l):i≤l), all common-site notation as before. The complete-square relation incidence for a nonzero symmetric quadratic coefficient tuple has dimension≤(j−1)L+f+jk+S0−1≤jL−δ−1, strictly small. For all-linear relation use uniform derivative rank≥r−j: dimension≤jL−(r−j)+jk−1=jL−S0−δ+j−1<jL. Thus E independent dim jk+S0=r−δ at generic v_i. Only δ additional first-block dimensions are needed for upper fill.

## 4. Add δ selected genuine radial columns without needing any skew repair

Inductively suppose E and a corrected radial vectors R_i(v_i) (a<δ, distinct indices) independent on generic velocities. Choose one new index u and vary its velocity w; fix all j−1 others generically. All a previously chosen radial vectors are therefore constant in w. The preceding E columns involving only these j−1 fixed velocities plus a radials span a constant plane F of dimension F_a. All remaining leading generators in C^r/F are k+j−1 linear columns H_Q(w)K_u,P_Q(v_i,w) and one quadratic Q(w). Their rankdrop has codimension≥2 in w:
- relation with nonzero quadratic scalar: complete square gives each fixed parameter solutions dim≤f+F_a; parameter dimension k+j−1, total≤f+jk+S0+a−1≤L−δ+a−1≤L−2.
- all-linear with a_i=0: nonzero k0 polar rank modulo F≥r−j−F_a=k+δ−a, projective parameter dim k−1, total dim≤L−δ+a−1≤L−2. Empty if k=0.
- all-linear with some a_i≠0: preceding velocities generally independent mod K so x≠0. If rank deficiency d (including d=0), linear equation rank modulo F at least r−d−F_a=k+j+δ−a−d. Parameter dimension ≤k+j−2−d by §2 (for d=0 obvious). Incidence dim≤L−δ+a−2≤L−3. Negative dimension strata omitted. The rank bounds and union work for arbitrary constant F of stated dimension; no independence of F from Q required.

Consequently the linear/quadratic column list is independent generically and has no rank-drop divisor. If the new corrected cubic R_u(w)=C(w)−H_Q(w)s_u H_u(w), projected to C^r/F, were identically in their fraction-field span, all its unique rational coefficients would be polynomials: at every height-one prime some column minor is invertible, so Cramer's rule gives integral coefficients there, and the polynomial UFD intersection gives polynomial coefficients globally. Homogeneity makes them degree2 on the linear columns, degree1 on the quadratic column. (No claim of reflexivity after arbitrary cubic additions is required for this simpler no-generic-dependence test.)

Fix Q, the constant F arbitrary (F_a m_a Grassmann parameters), K_u arbitrary (kr), preceding velocities ((j−1)L), H_u and s_u arbitrary (r H2dim+Lr). For fixed such aux, the projected genuinely general C tuple is an arbitrary m_a-tuple of mixed cubics, shifted by the known cubic correction. Identical membership as just proved requires a polynomial representation with parameter count≤(k+j−1)b_2+L. Hence the codimension in C coefficient space is at least m_a H3dim−(k+j−1)b_2−L. Gate UpRad_a strictly exceeds all aux dimension; finite charts and constructible polynomial-representation equations give a proper bad projection even permitting arbitrary correlated choices. Thus the actual new radial is independent generically. Simultaneous generic opens preserve preceding independence; induct through a=δ−1. All δ selected corrected real radial vectors augment E to span C^r exactly. No skew repair is needed because the goal here is upper fill, rather than lower independence.

## 5. Projection down to every deeper upper room

The abstract result above holds for generic Q,C with r0 rows, arbitrary surjective B̃_i to C^r0 and arbitrary quadratic corrections. For actual smaller r (R≤R0), extend the genuine generic tuple Q,C to generally chosen r0 rows; extend each actual B_i to surjective B̃_i with first r rows actual and ker K̃_i⊂K_i, lift H_i with first r rows actual, and choose right inverse s̃_i. On projecting to the actual r rows, each auxiliary E column belongs to actual E, and projected radial differs from actual R_i only by a vector H_Q(v_i)k_i with k_i∈K_i because B_i(s̃_i H̃_i)=H_i=B_i(s_i H_i). The abstract r0 spanning list therefore projects to a spanning list in actual C^r. This is an algebraic proof of a property of actual smaller jets; added rows are not asserted to be actual geometric jets.

In the true normalized star, each active linear slice quotient is filled independently by its B_i surjection; their simultaneous kernel directions in the quadratic slice generate actual E modulo the j value lines, and the corrected radial operations are genuine. Hence actual E plus the proved radials spanning C^r gives full upper rank by the real determinant. No higher skew columns are needed on this side. This extends all deeper R≤R0, including pure γ=0.

## 6. Sufficient size regime and remaining upper rooms

For bounded h and L sufficiently large relative to j, the gates are easy: m_a≥k+j+1≥L/c, H3dim≥L³/24, H2dim≤L²/2, F_a m_a≤L²/4, and the RHS of UpRad_a ≤(3/2)L³+O(L²), so e.g. L≥100c with h≤min(L/(j+2),L/12) and the explicit f-gate suffices. If h>k, the f-gate follows from L/(j+2)≥S0+δ, imposing L≥(j+2)(S0+j). These are only convenience sufficient conditions; exact gates are stated above.

The remaining dense-star upper rooms are the negative congruent values with R0<R<0. Their number is limited by S0 and independent of M. For j=2 none remain (R0 is nearest −3/−2/−1), reproducing the separate theorem. For j=3,c=4, only R=−1 (when L≡3 mod4) or R=−2 (when L≡2 mod4) can remain: R0 takes −6,−5,−4,−3 depending on L mod4. These require genuine simultaneous skew rank increments, not another radial-only filling argument.
