# All odd-b a3 gap5 critical ceilings via complete-conic motifs on 6,7,8 blocks

30 December 2026 JST. New characteristic-zero deduction from the audited / independently reviewed gap4 conic-incidence method, with three fixed literal clique motifs and four small literal Gale cases. No Lean or full AOP claim.

## Exact physical reduction

For b=2m+1,c=2m+6 and m≥8, critical ceiling r=3m+5, since 3bc−(3m+4)(b+c+1)=2m−14>0 and (3m+5)(b+c+1)−3bc=2m+22>0. Use m paired width-two blocks B_j,C_j, one width-one B_0, and common C0 width6. The 3m+1 old marks are exactly the previous width-one construction: in block j three use true A basis P_j, B lines (1,0),(0,1),(1,1), C vectors e_j1,e_j2,e_j1+e_j2+v_j, now
    v_j=(α_j1,α_j2,α_j3,α_j4,α_j0,1).
The B_0 mark uses x0=(1,2,5), B_0 basis and C w0=e5. The common AB radial annihilator is ⊕ W_j (dim3) plus W_0=x0^⊥ (dim2). W_j coordinates as previous, foreign normal n_j(x)=(1/u₁,−1/u₂,1/u₃) for u=P_j^{-1}x, W_0 coordinates fixed (−2,1,0),(−5,0,1), foreign normal n_0(x)=(L₂(x),−L₁(x)). Own quotient tangents full. Exact old conormal solve when paired N_jk invertible: each F_j freely on C0 with F_j(v_j)=0 and F_j(e5)∈line n_j(x0), its own C_j values zero and foreign F_j(e_kh)=−Π_jkh F_j(v_k). For F_0 require F_0(e5)=0, and for each paired k use a_h=n_0(P_k e_h), a_1,a_2 independent, ξ solve ξ₁a₁+ξ₂a₂=a₃; then F_0(e_kh)=μ_h a_h and μ₁ a₁+μ₂ a₂=t_k a₃−F_0(v_k), t_k arbitrary. Exactly same literal solve as AOP-2-A3-Gap4-Odd-Ceilings-Conic-Incidence-Motifs.md.

Add FOUR true marks x^(1..4)=(1,0,1),(0,1,0),(1,1,4),(1,3,10), C factors e1,..,e4, arbitrary paired B components y_j^l and scalar1 on B_0. All x factors and x0 off standard conic; their W_0 foreign lines are pairwise distinct. After the new B arms:
- Paired F_j(e_l)=λ_jl n_j(x^l), l1..4; F_j(e5)=λ_j0 n_j(x0); F_j(e6)=−Σ_{s=1..4,0} α_js λ_js n_j(x^s). Exactly FIVE independent scalar variables per paired source. Thus H_jk=F_j(v_k)=Σ_s Δα_s λ_js n_j(x^s).
- F_0(e_l)=θ_l n_0(x^l), l1..4, F_0(e5)=0,F_0(e6)=u0∈W_0; six shared variables plus m local scalars t_k.
The remaining ordinary C-arm rows are eight per target k:
    −Σ_{j≠k} ℓ_j^l Π_jkh H_jk + ℓ_0^l F_0(e_kh)=0, l1..4,h1,2.
Use also global C0 rows of the four new marks; no need their A-arm rows. Prove zero residual conormal.

## True clique poles and fixed motif ranks

Use complete graph motifs of sizes6,7,8. In each choose all 3m0 actual A basis factors X(t)=(1,t,t²) on the common smooth conic with all nodes distinct. All internal pairs therefore conic-incidence edges; no internal nonedge must be separated. Every six-point determinant has nonzero first differential by six-node Vandermonde compatibility (audited gap4 method), hence a generic transverse perturbation η of the actual third coordinates makes all internal determinants nonzero with simple zero at η=0. Each paired foreign normal matrix N_jk has rank2 at the conic and right null p_jk with all components nonzero, left null q0_j=((t₂−t₃)²,−(t₁−t₃)²,(t₁−t₂)²). Its literal projector Π_jkh has at η=0 a simple rank-one residue, sending scalar q0_j(H_jk) to genuine eight-output vector (p_jk,h ℓ_j^l(n_j(P_k e_h)))_{l,h}, up to a nonzero scalar. This is the previously proved true conic pole.

For each source, outgoing scalar row k has five coefficients (Δα_s q0_j(n_j(x^s)))_s. All source input matrices rank5 (degree5,6 or7), verified exactly. At each target the incoming deg=m0−1 pole vectors are independent, and the actual extra width-one vector w_0k=(ξ_h ℓ_0^l(a_h))_{l,h} is outside their span: exact matrix adding it rank deg+1 (6,7,8 respectively). Check n_0 first pair independent, ξ computed with nonzero components, all edge normal ranks2 and actual nonzero-coordinate conditions, plus global shared-variable rank: ℓ_0^l(n_0(x^h))≠0 for all h≠l and the four ℓ_0^l span W_0*. All witnessed by literal rational minors checked over GF1009 for motif sizes6,7,8.

## Full actual matrix and arbitrary clique gluing

At each target change rows invertibly so first deg rows pair independently with incoming pole vectors and remaining 8−deg annihilate their span. Multiply only the first deg rows by η. Their leading equations recover individual edge source scalars, all other regular terms disappear. The remaining unscaled rows have a finite limit because leading simple-pole residues cancel. No need calculate their regular paired-block terms: in the limiting kernel every paired source rank5 already forces all five λ_js=0. Then global C0 rows force all θ_l=0 and u0=0 by the checked nonzero cross-evaluations and W_0* span. Finally each local scalar t_k is killed by the remaining target row quotient because its literal w_0k is outside the incoming pole column span. Hence limit matrix injective. Nonzero minor persists at actual nonzero η, giving zero true conormal.

For a sum of these clique sizes, independently generically transform each motif's A bases by GL(A), keeping x0 and all four new x factors fixed. Each motif's verified internal ranks, width-one conditions, local coordinates and conic-edge transverse property are nonempty opens/unchanged topological relations under transform. Generic independent transforms break all cross-motif six-point conics and retain relative nonzero coordinates, as in prior audited motif gluing. A shared transverse η then has poles only inside motifs. Exact same kernel argument: scaled source rows kill all λ, then shared six variables by global C0 rows, then local t_k by target quotient. No cross-motif rank condition assumed.

All m≥18 are sums of 6,7,8: representatives 18,19,20,21,22,23 then add6. Also m12,13,14,15,16 and m8 are such sums. Remaining m≥8 are m9,10,11,17, where literal GF1009 actual Gale seeds establish injective Gale rank:
    m9  domain160 codomain200 rank160;
    m10 domain210 codomain252 rank210;
    m11 domain266 codomain310 rank266;
    m17 domain728 codomain784 rank728.
Each checks independent radial AB span, all local normal dimensions d=m−4 (sum domain exact, each individually at least d), full Gale row rank and each one-column deletion full (actual nonzero last coordinates), then actual injective Gale yields full affine tangent span by exact descent. No numerical-only claim.

For strict m3..6 the ceiling is r=3m+4, d=ab−r−(a+b−2)=m−3=0,1,2,3 respectively, covered by established actual fixed-codim all-rank theorems. At m7 the format is perfect with r=3m+4; the just-proved odd gap5 floor (fixed d4) gives both sides. Smaller b here are outside the strict critical region.

Thus odd gap5 ceilings all established subject to independent audit. Combining all gap5 parity cases yields entire gap5 critical and lower/upper ranks (by taking subsets / extending spanning tuples), not the general AOP conjecture.

## Literal evidence

AOP-2-A3-Gap5-Odd-Ceil-Motif-Exact-Raw.json (three clique seeds, 11,522 bytes), ...Motif-Replay.js (4,611 bytes). Exact GF1009 generated and literal replayed, all source rank5 and combined target ranks6/7/8, global rank gates. No polynomial finite-field solutions need lifting: actual t integer lifts on the standard conic give all internal edge identities over C, and every individual six-point determinant has nonzero derivative. All rank minors rational with unit denominators.

Small actual Gale cases in AOP-2-A3-Gap5-Odd-Ceil-Small-Exact-Raw.json (32,448 bytes), ...Small-Replay.js (2,381 bytes). All exact GF1009 ranks executed, raw literal factors saved, replay available. This uses only four finite small sizes in conjunction with symbolic all-size motif gluing.
