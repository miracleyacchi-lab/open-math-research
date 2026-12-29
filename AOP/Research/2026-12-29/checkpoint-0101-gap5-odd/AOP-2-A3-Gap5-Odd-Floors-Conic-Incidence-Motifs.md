# All odd-b a3 gap5 critical floors by five/six-degree true conic motifs and width-one local correction

30 December 2026 JST. New characteristic-zero proof with twelve fixed rational motif certificates and four small exact cases, pending independent audit. Uses the audited actual conic-incidence method and width-one block solve from the gap4 work. No Lean or complete AOP claim.

## 1. Exact physical conormal parametrization

Let b=2m+1,c=2m+6,r=3m+4 for m≥7. Then the critical floor is r, with N−r(b+c+1)=2m−14≥0. Use m width-two paired blocks in B,C, one width-one block B_0, and C0 width6. Base 3m+1 actual marks: per paired block j, true A basis P_j, B lines (1,0),(0,1),(1,1), C marks e_j1,e_j2,e_j1+e_j2+v_j, with
    v_j=(α_j1,α_j2,α_j3,α_j0,τ_j,1) in C0.
The B_0 mark has x0=(1,2,5), one-dimensional B basis and C w0=e4. As in AOP-2-A3-Gap4-Odd-Ceilings-Conic-Incidence-Motifs.md, radial annihilator is ⊕ W_j plus W_0=x0^⊥; W_j dim3 has true local row covectors (y₂,y₁,y₁−y₂), W_0 dim2 has fixed coordinate basis (−2,1,0),(−5,0,1). Foreign normal n_j(x)=(1/u₁,−1/u₂,1/u₃) in W_j for local u=P_j^{-1}x, and n_0(x)=(L₂(x),−L₁(x)) in W_0. All paired own quotient tangents fill W_j*; width-one own fills W_0*.

For paired F_j:C→W_j, its values on C0 satisfy F_j(v_j)=0 and F_j(e4)∈C n_j(x0); own C_j values zero, all other C_k solved as −Π_jkh F_j(v_k), h1,2, when true three-normal matrices N_jk invertible. For W_0 component F_0:C→W_0, require F_0(e4)=0. For target k put a_h=n_0(P_k e_h), h1,2,3, let ξ solve ξ₁ a_1+ξ₂ a_2=a_3 (first pair independent). Then F_0(e_kh)=μ_h a_h, h1,2, with
    μ₁ a_1+μ₂ a_2=t_k a_3−F_0(v_k),
where t_k free per target. This is precisely the literal foreign solve with third old C value t_k a_3.

Add three actual marks x^1=(1,0,1), x^2=(0,1,0), x^3=(1,1,4), C factors e1,e2,e3, arbitrary B components y_j^l and scalar1 on B_0. The three B arms leave each paired block variables
    F_j(e_l)=λ_jl n_j(x^l), l1,2,3,
    F_j(e4)=λ_j0 n_j(x0), F_j(e5)=u_j∈W_j,
    F_j(e6)=−Σ_{s=1,2,3,0} α_js λ_js n_j(x^s)−τ_j u_j,
thus seven variables per source. H_jk=F_j(v_k)=Σ_s Δα_s λ_js n_j(x^s)+Δτ u_j.
For F_0 after B arms there are seven shared variables (F_0(e_l)=θ_l n_0(x^l) for l1..3, F_0(e4)=0, F_0(e5),F_0(e6) arbitrary W_0), plus the m free local t_k. Total 8m+7 variables.

Remaining exact ordinary C-arm rows at every target k:
    −Σ_{j≠k} ℓ_j^l Π_jkh H_jk + ℓ_0^l F_0(e_kh)=0,
l1,2,3; h1,2, with ℓ_j^l(w)=w(x^l,y_j^l), ℓ_0^l(w)=w(x^l).
There are also 21 global rows: for each new mark l, five other C0 coordinate evaluations (two other e_h among first3, e4,e5,e6) and two A-test evaluations independent modulo x^l (fixed test directions e0,e1; e0,e2; e0,e1 respectively). These global rows do not use any local t_k, since they involve only C0 values and first-factor evaluations at new z=e_l. Full row rank of all 6m+21 remaining equations gives true conormal dim (8m+7)−(6m+21)=2m−14 exactly.

## 2. Genuine 5/6-degree conic graphs and local ranks

Use fixed motifs m0=12,...,23 with degrees:
- even m0: every vertex degree5 (cyclic distance1 or2 plus opposite matching).
- odd m0: vertex0 degree6, all others5 (cyclic distance1 or3, add edges 0−2,0−4 and a matching of all other unmatched vertices using nonedges). Exact edge lists are raw.
At the initial common conic take literal distinct nodes X(t)=(1,t,t²) for every A basis column. The six-point conic determinant derivative in the actual third-coordinate perturbations is the Vandermonde compatibility row, as proved and audited in the earlier gap4 motif theorem. The exact certificate verifies full edge row rank (|E|), an exact modular kernel displacement f breaking every nonedge to first order, and distinct globally used nodes. Lift f rationally by solving on the recorded edge pivots with free coordinates integer-lifted (nonzero denominators); then use the same characteristic-zero IFT proof to obtain actual A curves P_j(ε) with exactly these graph conic incidences for small ε≠0. The normalized edge conic equation is Q0+εR_jk(X)+O(ε²) where R_jk is literal rational degree≤4 interpolation of −f at the six nodes. Relative nonzero coords, rank2 edge normal matrices, and simple transverse conic gradients persist.

Under a fresh transverse η perturbation of the actual graph, each ordinary rank-one edge residue has source scalar q_jk(H_jk) and target six-vector
    w_jk=(p_jk,h ℓ_j^l(n_j(P_k e_h)))_{l1..3,h1,2}
times a nonzero scalar (sign of ordinary row immaterial). Here p_jk is right null of N_jk, q_jk is left null, exactly the conic cross-coefficient vector. This is the audited actual adjugate residue, not an abstract normal plane.

For each target of degree5, the exact check proves the five incoming vectors independent and the following true width-one local vector OUTSIDE their span:
    w_0k=(ξ_h ℓ_0^l(a_h))_{l,h}.
It is exactly the contribution of t_k to F_0 ordinary rows with shared θ,u0 zero; in general it is its derivative, independent of shared values. The target matrix with the additional column w_0k is rank6. At degree6 target its six incoming vectors alone rank6. The checker verifies n_0 first two local normals independent and ξ valid (both nonzero), all reciprocal edge rank2 and nonzero-component right nulls. All these are true ordinary nonempty opens at the initial conic and persist along the actual small ε graph deformation.

## 3. Source rank and global 21 rows on paired residual variables

At initial common conic, q0_j=((t₂−t₃)²,−(t₁−t₃)²,(t₁−t₂)²), signed cross-coefficients of Q0 in own A basis. All q0_j(n_j(x^s)) nonzero since these fixed x lie off Q0 and have nonzero local coordinates. Let M_j be d_j×5, row
    (Δα_s q0_j(n_j(x^s)) for s=1,2,3,0; Δτ).
Every M rank5 by exact check. Let N_j row Δτ q'_jk, where q'_jk is the signed cross-coefficient vector of R_jk at P_j(0). The derivative due to actual motion of P_j is common to all its edges; using γ=qbase_j(ε)(u) (where qbase is the cross-vector of Q0 in the CURRENT moving basis) absorbs this common variation exactly, as in the independently audited even-floor normalization.

If d_j=5, choose any two leading basis vectors u^0 of ker q0_j; if d_j=6, restrict additionally to Z_j N_j u^0=0 for a left null row Z_j of M, giving one-dimensional line because rows q0_j,Z_j N_j independent (exact checked). Set λ_s=ε λ_s^*, γ=ε γ^*; divide the true edge input equations by ε. Leading solve is
    M_j z = −N_j u^0,  z=(λ1^*,λ2^*,λ3^*,λ0^*,γ^*).
The exact certificate checks its unique solutions for every chosen u^0. The literal complement-chart normalized equations are analytic and leading full rank: for degree5 M invertible; for degree6 M rank5 plus one independent complement row on ker q0 after a nonzero u-coordinate normalization. Therefore the true source rank equals d_j for small ε and its residual kernel has dimension 7−d_j, with basis limits u→u^0, λ_s/ε→z_s.

On direct sum of paired residual kernels, scale each C0 row involving λ_s and each A row by 1/ε, leaving u rows unscaled. Limiting GLOBAL rows for each l are the three s≠l (within indices1,2,3,0), then e5,e6 and two A rows:
    z_s ℓ_j^l(n_j(x^s)),
    ℓ_j^l(u^0), −τ_j ℓ_j^l(u^0),
    z_l n_j(x^l)(X_test,h,y_j^l), h1,2.
All evaluated at initial true common-conic coordinates. Exact global 21×(sum residual_j dims) matrix full row rank21 for every motif. This only asserts onto from PAIRED residual variables; we need not use the seven shared W_0 variables to fill global rows. Thus at some sufficiently small actual nonzero ε, all source rank, target rank including w_0k, and global rank21 coexist on the real exact-incidence graph.

## 4. Full row rank despite nontrivial regular terms

Fix that exact graph and perform fresh transverse η deformation. At each target of degree d_k (5 or6), use constant invertible row change so first d_k rows identify the independent incoming edge-pole vectors and remaining 6−d_k rows annihilate them. Multiply the first d_k rows by η. Their limiting equations are exactly all scalar edge input functionals via invertible target changes and nonzero edge scalars; nonedge and W_0 terms regular and vanish. The remaining rows are left unscaled, and have finite limits since their leading simple-pole terms cancel. They may contain arbitrary regular paired-block coefficients; none need be calculated. On local variables t_k their limiting map is precisely the projected w_0k, which is nonzero at every degree5 target, and there are ZERO remaining rows at any degree6 target. No other target's t_k appears, and no global row uses any t_k.

Now solve arbitrary right-hand sides of the limiting matrix, in this order:
1. Scaled ordinary edge rows: every source rank d_j, so find a particular paired solution of all directed edge scalars.
2. Global 21 rows: change paired coordinates within their exact source kernels, using the onto global restriction of §3. Set shared W_0 variables to zero throughout (permissible), or hold any chosen values fixed.
3. Each degree5 unscaled remaining target row is filled by its own independent scalar t_k using its nonzero projected w_0k. This adjustment does not change either earlier set of rows. At degree6 no such row or constraint exists; t_k may be zero.
Thus the complete limiting (6m+21)-row map onto, independent of any unresolved regular subleading paired-block entries. A nonzero full-row minor persists for sufficiently small actual nonzero η. The exact physical matrix of §1 then gives expected affine conormal dimension. No fake independent block choices.

## 5. Arbitrary sizes and small strict cases

For every m≥12 express m as a sum of motif sizes12..23 (one size12+s and repeated12). Independently apply generic GL(A) transformations to each entire motif's old A bases, with x0,x^l fixed, C0 common, y components assigned motif-wise. As proved previously, each motif's internal source/target/global rank opens are nonempty (identity witnesses); exact internal graph conics and available transverse paths are preserved. Generic independent transforms break every cross-motif conic and keep all relative coordinates and B_0 local opens. All leading scaled ordinary rows split motif-wise. Global rows have full rank21 already on one motif's paired residual variables; independent local t_k correct every degree5 unscaled target row across all motifs. The above proof therefore applies for all m≥12 without more finite checks.

For m<7 in the strict region, critical floor is r=3m+3 (since 3bc−(3m+4)D=2m−14<0); it equals the previously proved odd gap4 floor at c−1 and extends independently in C by adding the r radial C-arm directions. For m7, d=ab−r−(a+b−2)=4, covered by the accepted fixed codim4 theorem (a3,b15). The four remaining sizes m8..11 have direct exact actual GF1009 Gale seeds: domain/codomain ranks 140/138→138, 186/182→182, 238/232→232, 296/288→288. Each checks radial AB span independent, all local normal dimensions d=m−3 (literal domain sum achieves expected), Gale row rank full and every one-column deletion full, so actual c-dimensional nonzero last-factor realization exists. The surjective normal Gale map yields the expected underabundant affine rank by the exact standard descent theorem; no numerical surrogate. Raw and replay AOP-2-A3-Gap5-Odd-Floor-Small-Exact-Raw.json, ...Small-Replay.js.

Thus all strict odd-b gap5 critical floors established subject to audit. This note does not establish odd gap5 ceilings.

## 6. Exact custody

Twelve motifs m0=12..23 all literal GF1009 checks pass, seed901 and independent literal-input replay twice. Raw split AOP-2-A3-Gap5-Odd-Floor-Motif-Exact-Raw1.json (sizes12..14), Raw2.json (15..17), Raw3.json (18..20), Raw4.json (21..23). Companion ...Motif-Replay.js loads supplied actual t,f,v,y, graph and computes every edge Jacobian, nonedge, source M/N/normalized residual, incoming-plus-width-one vector rank, exact 21 global rows and pivots. Literal edge pivots provide exact characteristic-zero rational f lift as in prior audited motif proof; all finite rank checks are rational minors on true points. The four direct small cases have their separate raw/replay. Disjoint motifs prove all larger integer widths by exact gluing, not extrapolation.
