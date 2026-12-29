# All even-b a3 gap5 critical floors via the existing exact conic motifs

30 December 2026 JST. New deduction with seven additional fixed residual-rank certificates, no new conic graph search. Uses the independently audited actual conic-incidence method in AOP-2-A3-Gap4-Even-Floors-Conic-Incidence-Motifs.md and the size7–9 graph raw data from AOP-2-A3-Gap4-Odd-Ceilings-Conic-Incidence-Motifs.md (same IFT argument). No Lean or full gap5 claim.

## Exact physical matrix

Let b=2m,c=2m+5,r=3m+2 in the strict region. The floor is this r because N−r(b+c+1)=4m−12≥0 for m≥3, whereas (r+1)(b+c+1)−N=18>0. Split B into m width2 blocks, C into m width2 blocks and C0 width5. Use 3m old literal marks: P_j A basis, B lines (1,0),(0,1),(1,1), C vectors e_j1,e_j2,e_j1+e_j2+v_j where v_j=(α_j,β_j,τ_j,σ_j,1). As in the previously audited exact solve, radial W_j has dim3; F_j:C→W_j is determined by its C0 values annihilating v_j and the foreign solve F_j(e_kh)=−Π_jkh F_j(v_k), h1,2, with own C_j values zero. All formulas and rank conditions are on actual basis-relative reciprocal normals n_j(x).

Add two actual marks with x¹=(1,0,1), x²=(0,1,0), C=e1,e2 in C0, arbitrary B components y_j^l. Their B arms leave eight free variables per block:
    F_j(e1)=λ1 n_j(x¹), F_j(e2)=λ2 n_j(x²),
    F_j(e3)=u_j∈W_j, F_j(e4)=w_j∈W_j,
    F_j(e5)=−α_j λ1 n1−β_j λ2 n2−τ_j u_j−σ_j w_j.
Write H_jk=F_j(v_k)=Δα λ1 n1+Δβ λ2 n2+Δτ u_j+Δσ w_j.
The exact remaining ordinary rows are four per target k, Σ_{j≠k} ℓ_j^l Π_jkh H_jk=0 for l,h=1,2. The twelve global rows are for each l four C0 evaluations (e_{3−l},e3,e4,e5) and two independent A evaluations (same fixed test directions as earlier even floor). Hence (4m+12)×8m should have full row rank, giving conormal 4m−12 exactly.

## Motif graph and source/output ranks

Use the already preserved 4-regular graphs of motif sizes7,8,9 (odd-gap4 raw) and 10,11,12,13 (even-gap4 raw). In each the exact edge compatibility Jacobian has full rank2m0 and the supplied rational tangent displacement f breaks every nonedge at first order; as already proved, actual A triples P_j(ε) follow a complex analytic IFT path from a common conic to the exact incidence graph (edges only), all other coordinates good. Raw data from those earlier files pins the same t_i, edge lists, rational pivot-lifted f and six-node quartic R_jk from q0+εR_jk. No new IFT input assumed.

At the edge poles, exact rank-one residue of Π_jkh under a fresh transverse η deformation has scalar functional q_jk(H_jk) and target vector (p_jk,h ℓ_j^l(n_j(P_k e_h)))_{l,h}. Checker uses literal newly chosen y_j^l and confirms the four incoming vectors independent for every target at the original common conic. This persists along the first IFT deformation.

At the source j on the common conic all q_jk share q0_j. Let a_j=q0_j(n_j(x¹)), b_j=q0_j(n_j(x²)), both nonzero. Its four outgoing input equations then factor through (λ1,λ2,q0_j(u),q0_j(w)), with 4×4 matrix M_j rows (Δα a_j,Δβ b_j,Δτ,Δσ). Exact check proves invertibility at every source. Therefore its actual rank4 persists for small ε and its residual kernel dimension4. To control the global rows, need the correct first-order λ values on this exact kernel.

Let q'_jk be the cross-coefficient vector of the rational quartic interpolant R_jk, viewed as the normalized conic perturbation, in true P_j(0) coordinates. As in the audited even-gap4 proof, the cross-vector qbase_j(ε) of the fixed Q0 in the CURRENT moving basis absorbs the common movement of P_j; q_jk=qbase_j(ε)+ε q'_jk+O(ε²). Take arbitrary leading (u^0,w^0)∈ker q0_j⊕ker q0_j, a four-dimensional space. Set λ_l=ε λ_l^*, qbase_j(ε)(u)=ε γ_u, qbase_j(ε)(w)=ε γ_w. The remaining two coordinates for each u,w are fixed to those of u^0,w^0 on a fixed complement chart. Divide the exact four equations by ε. The limiting four unknowns (λ1^*,λ2^*,γ_u,γ_w) solve uniquely
    M_j z = −N_j^u u^0−N_j^w w^0,
where N_j^u row Δτ q'_jk and N_j^w row Δσ q'_jk. This literal normalization is invertible in the complement chart near ε=0, and coefficient M_j invertible, so the analytic exact kernel has generators with prescribed u,w limit and λ_l/ε→z_l. Use a basis of four (u^0,w^0) pairs from ker q0_j. The exact certificate records and checks every such solution and each invertible M_j.

## Global rows and true matrix lift

On the direct sum of these four-dimensional source kernels, for each l scale the global row at e_{3−l} and both A evaluation rows by 1/ε. The other three C0 rows remain unscaled. Their limiting evaluations on the four generators per block are respectively
    z_{3−l} ℓ_j^l(n_{3−l}),
    ℓ_j^l(u^0),
    ℓ_j^l(w^0),
    −τ_j ℓ_j^l(u^0)−σ_j ℓ_j^l(w^0),
    z_l n_j(x^l)(X_test,h,y_j^l), h1,2.
Exact 12×(4m0) matrix rank12 in every motif. Thus all internal source ranks, output ranks, and global rank12 hold simultaneously at one sufficiently small actual nonzero ε.

Apply the fresh transverse pole deformation η to the exact previous-conic graph. Scale ordinary rows by η, leave global rows unscaled. Leading nonedge entries vanish, edge rank-one columns remain. At each target the independent four incoming vectors make leading ordinary rows equivalent to scalar edge input equations; each source has rank4, with its exact residual kernel as above. The global rows have full rank12 on that kernel. Hence combined leading matrix full row rank and genuine actual nonzero minor for sufficiently small η≠0.

For any m≥7 express it as a sum of motif sizes7..13 (one size7+s, 0≤s≤6, plus repeated7). As in audited even-gap4 §7, independently transform each motif's entire old A bases by generic GL(A), retaining the same new factors x¹,x² and C0 directions. Internal exact conic topology and rank opens persist (true at identity); every cross pair not conic on a nonempty GL open, all relative coordinates nonzero likewise. A shared true transverse perturbation now gives leading ordinary equations motif-wise, and global twelve rows have full rank already on any one motif's source kernel, so the gluing proves all m≥7.

For m=3,4,5,6 the fixed codim parameter d=ab−r−(a+b−2)=m−3 is 0,1,2,3, respectively; these are the previously established exact actual fixed-rank theorems (in a3 with b=6,8,10,12 they satisfy each stated width threshold). Thus all strict even-width gap5 critical floors established subject to independent audit. Unbalanced widths below the strict range governed separately. Gap5 ceilings and odd-width gap5 floors are not inferred.

## Exact custody

New raw AOP-2-A3-Gap5-Even-Floor-Motif-Exact-Raw1.json (m7–9, 16,962 bytes) and ...Raw2.json (m10–13, 32,303 bytes) preserve actual v,y values, output columns, every M/N/normalized residual generator and global row/pivot. Companion AOP-2-A3-Gap5-Even-Floor-Motif-Replay.js uses exact GF1009 arithmetic, loads the earlier t,f,edge input files AOP-2-A3-Gap4-Odd-Ceil-Motif-Exact-Raw.json and AOP-2-A3-Gap4-Conic-Motif-Exact-Raw1.json, recomputes all rational source/output constructions and checks literal raw identity. All seven global ranks=12, all source rank4 and output rank4; executed twice including literal replay. These are rational minors (unit denominators) with prior exact IFT rational lifts, and constitute symbolic arbitrarily-many-width proof via repeated motifs, not numerical width extrapolation.
