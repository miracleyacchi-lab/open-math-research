# Complete odd-b a3 gap4 critical ceilings by genuine conic-incidence motifs with one width-one block

30 December 2026 JST. New characteristic-zero proof with five exact fixed small seeds, pending independent audit. Uses the preceding audited even-b conic-incidence method and exact physical block solve, but no first-order source-kernel repair is necessary here. No Lean or novelty-priority claim.

## 1. Exact physical normalization with width-one block

Set b=2m+1,c=2m+5,r=3m+4. For m≥3 these are the strict-range critical ceiling counts: r(b+c+1)−3bc=m+13>0, and 3bc−(r−1)(b+c+1)=3m−6>0 for m>2. Decompose B into m width-two blocks B_j and one width-one block B_0. Decompose C into m width-two C_j and C0 of width5 with coordinates e1,...,e5. (Capital C0 is the common five-coordinate last space, distinct from the one-dimensional B_0.) Use 3m+1 base literal marks. The three in each width-two block j have a true A basis P_j, B vectors (1,0),(0,1),(1,1), and C vectors e_j1,e_j2,e_j1+e_j2+v_j. Here v_j=(α_j1,α_j2,α_j3,α_j0,1) in C0. The one mark in B_0 has x0=(1,2,5), B_0 basis vector, C mark w0=e4∈C0.

Common AB radial annihilator is ⊕ W_j (dim3 each) plus W_0=x0^⊥⊂A* (dim2). For W_j in its local true A basis use row B covectors (y₂,y₁,y₁−y₂). Its foreign contraction normal line is n_j(x)=(1/u₁,−1/u₂,1/u₃), u=P_j^{-1}x, with all coordinates nonzero. Own projected tangent fills Q_j=W_j*. In W_0 use basis (−2,1,0),(−5,0,1). Define n_0(x)=(L₂(x),−L₁(x)) in W_0 (the row basis evaluations L₁,L₂); it is the foreign normal line and all required n_0 are nonzero. Own width-one projected A tangent fills W_0*.

A genuine conormal is a tuple F_j:C→W_j and F_0:C→W_0. When all pair reciprocal matrices N_jk invertible (j≠k between width-two blocks), the exact old constraint solve from AOP-2-A3-Gap4-Physical-Block-Five-Variables.md applies: F_j vanishes on its two own C_j coordinates, F_j(v_j)=0, and for k≠j,
    F_j(e_kh)=−Π_jkh F_j(v_k), h=1,2,
where Π=N_jk E_hh N_jk^{-1} for the three foreign normal columns. Its additional constraint from B_0 mark is F_j(e4)∈C n_j(x0). Hence F_j on C0 has dimension 3(5−1)−2=10 and extends uniquely to the rest.

For F_0, the old B_0 mark gives F_0(e4)=0. In any paired block k require n_0(P_k e1),n_0(P_k e2) independent, and the third line having both coordinates nonzero in their basis (literal checks below). Let the three normal columns be a_1,a_2,a_3, and let ξ=(ξ₁,ξ₂) solve ξ₁ a_1+ξ₂ a_2=a_3. The local foreign constraints are
    F_0(e_k1)=μ₁ a_1, F_0(e_k2)=μ₂ a_2,
    μ₁ a_1+μ₂ a_2= t_k a_3−F_0(v_k),
with t_k free (value at the third old C mark is t_k a_3). Thus freely choosing F_0:C0/<e4>→W_0 plus one scalar t_k per k parametrizes its exact old conormal. This gives dimension m+8. The whole base conormal dimension 11m+8 matches 3bc−(3m+1)(b+c+1), though base independence is not necessary for the later full-rank implication.

Add three actual marks with fixed first factors
    x¹=(1,0,1), x²=(0,1,0), x³=(1,1,4),
C factors e1,e2,e3 in C0, and B components y_j^l in each paired block and scalar 1 in B_0. These x factors and x0 all lie off the standard conic X₀X₂−X₁²=0, and the n_0(x^l) are pairwise nonproportional. For W_j the three new B arms impose F_j(e_l)=λ_jl n_j(x^l), l=1,2,3; already F_j(e4)=λ_j0 n_j(x0). Then F_j(e5)=−Σ_{s=1,2,3,0} α_js λ_js n_j(x^s), with x^0=x0. Exactly four variables per paired block. Hence
    H_jk=F_j(v_k)=Σ_s (α_ks−α_js)λ_js n_j(x^s).
For F_0, new B arms impose F_0(e_l)=θ_l n_0(x^l), F_0(e4)=0, F_0(e5)=u0∈W_0. The five common variables (θ₁,θ₂,θ₃,u0 two coords) and the m local t_k remain. Thus altogether 5m+5 variables in the original conormal after B arms.

The remaining literal C arm rows at each target k are the six equations indexed by h=1,2 and l=1,2,3:
    −Σ_{j≠k} ℓ_j^l Π_jkh H_jk + ℓ_0^l F_0(e_kh)=0,
where ℓ_j^l(w)=w(x^l,y_j^l) and ℓ_0^l(w)=w(x^l) (B_0 coordinate 1). The paired-block own contribution vanishes. We will also use only the remaining C-arm rows on C0, without needing the new A-arm rows. Injectivity of this subset on the 5m+5 variables proves full true tangent rank.

## 2. Motifs and their actual conic pole construction

Use motifs of m0 vertices, sizes 5,6,7,8,9. For 5 and 6 use the complete graph (degrees4 and5 respectively); start with all triples of each motif on the common smooth conic X(t)=(1,t,t²) with all 3m0 t nodes distinct. Every pair is an edge and six distinct points give a unique conic. Relative local entries are all nonzero by Lagrange interpolation. The individual determinant differential in the third-coordinate perturbations is nonzero (six-point Vandermonde compatibility row); no simultaneous rank of all pair equations is needed here because no internal nonedges need separating.

For sizes7,8,9 use the 4-regular graph joining cyclic distance1 or3. Use exactly the characteristic-zero IFT construction proved in AOP-2-A3-Gap4-Even-Floors-Conic-Incidence-Motifs.md §3, but these distinct small raw seeds: perturb third coordinates X_i=(1,t_i,t_i²+δ_i), and for each graph edge impose the six-point conic determinant zero. At the common conic its derivative is a nonzero scalar times the row Σ f_i/∏_{h≠i}(t_i−t_h). The exact motif certificate verifies edge Jacobian rank 2m0 and a kernel displacement f pairing nontrivially with EVERY nonedge row. Lift rational f via edge pivot solve as in the audited even-width proof, then IFT gives analytic first deformation δ(ε) preserving graph edges precisely and separating all nonedges for small ε≠0. The edge constraints have simple transverse directions, and all relative nonzero-coordinate and rank-two edge conditions persist. No arbitrary modular cosix-point configuration is asserted complex.

For all motifs, at every edge N_jk has rank2, with nonzero-coordinate right null p_jk and conic left null q_jk. As proved in the audited even-width method, under any fresh one-parameter η perturbation transverse to the individual conic-edge divisors, the reciprocal-normal rank-one projector residues of Π_jkh are scalar multiples of n_j(P_k e_h) p_jk,h q_jk. Consequently the edge scalar source functional q_jk(H_jk) is sent to the genuine six-coordinate output vector
    w_jk=(p_jk,h ℓ_j^l(n_j(P_k e_h)))_{l=1,2,3; h=1,2}.
The common edge residue scalar is nonzero. Nonedge entries remain regular.

## 3. Source, target, and width-one extra rank checks

At the INITIAL common conic, every q_jk at source j is its identical conic cross-coefficient q0_j=((t₂−t₃)²,−(t₁−t₃)²,(t₁−t₂)²) in its own basis. Therefore its outgoing input map on the four scalar variables has row for k:
    ((α_ks−α_js) q0_j(n_j(x^s)))_s.
Unlike the even floor, these four variables contain no free W_j vector, so this matrix can have rank4 already at the common conic. The exact check verifies rank4 at every source (4 or 5 rows according to graph degree) of every motif. All q0_j(n_j(x^s)) nonzero, as confirmed explicitly. Thus source rank4 persists under the small conic-incidence preserving deformation ε where needed.

At each target k, the incoming w_jk column vectors of §2 are exact rank-tested together with ONE MORE literal six-vector from the width-one block. With F_0(C0)=0, the six outputs at e_kh of its local scalar t_k are
    w_0k=(ξ_h ℓ_0^l(a_h))_{l,h},
using ξ and normal columns a_h from the W_0 local solve above. The checker proves that every a_1,a_2 independent, ξ_1,ξ_2 nonzero, and the matrix [incoming w_jk for all graph neighbors j, w_0k] has rank degree+1 (5 or 6). Thus the incoming pole columns themselves independent, and the actual width-one local vector outside their span. All these assertions are computed at the common conic with literal A bases and y coordinates and persist for small ε, including along the true IFT deformation for sizes7–9. They are ordinary nonempty rank opens; no independent placement of normal vectors.

For global shared variables, when paired-block variables vanish, remaining C-arm equations on C0 kill all θ_l and u0: for h≠l, the row at e_h of new mark l is θ_h ℓ_0^l(n_0(x^h)), every such coefficient nonzero for the fixed x's; the rows at e5 are ℓ_0^l(u0), three functionals spanning W_0*. Both assertions separately verified exactly. This uses only literal C arms of the new marks and is independent of motif sizes.

## 4. Actual transverse η matrix and full column rank

Fix the above motifs after any necessary small internal conic-preserving ε deformation. Perturb the actual old A bases transversely to all graph-edge determinants with one fresh parameter η; choose a derivative outside every (nonzero) differential kernel hyperplane. For sufficiently small actual nonzero η all N_jk invertible. Thus exact physical parametrization §1 applies.

For each target k choose a constant invertible six-row change of basis whose last 6−deg(k) rows annihilate all incoming edge pole vectors w_jk, and whose first deg(k) rows identify their independent column space. Multiply only those first deg(k) rows by η. In the η→0 limit, the first rows now impose precisely the individual rank-one edge scalar input equations (nonzero scalar per edge). Nonedges vanish in these rows, and the regular F_0 entries vanish as well. The remaining unscaled rows have finite limits because their row combinations cancel exactly the leading simple-pole residues of every incoming edge; every other term is regular. In those remaining rows the regular width-one F_0 outputs are the exact projected vectors of §1. No assumption about their subleading paired-block terms is needed.

In the kernel of this entire limit matrix, the scaled ordinary rows and source rank4 first force ALL paired-block λ_js=0. The unscaled global C0 rows then force θ_1,θ_2,θ_3,u0=0 by §3. Finally the unscaled remaining target rows detect t_k w_0k, and w_0k is outside the span of the killed incoming pole vectors. Thus t_k=0 at every k. There is no nonzero kernel vector. A nonzero full-column minor of this rescaled actual matrix persists for sufficiently small nonzero η (rescalings and row changes are invertible there). Hence the true original conormal is zero, proving full affine tangent rank. This proof deliberately does not conflate singular-limit cokernel coordinates with an actual perturbed point; the invertible row operations give a genuine minor at actual η≠0.

## 5. All widths by disjoint motifs; small widths

For every integer m≥5 express m as a sum of motif sizes5..9 (one motif 5+s, 0≤s≤4, and remaining size5). Independently apply generic GL(A) transformations to each motif's old A bases while keeping x0,x¹,x²,x³ fixed. Its internal input ranks, incoming-plus-width-one output ranks, relative-coordinate opens, and nonzero local W_0 conditions are nonempty rank opens of the transform (true at identity) and all internal conic/divisor-transversality properties are preserved. For any cross-motif pair, independent transform freedom puts its A bases in general position (not six points on a single conic) on a nonempty open; cross relative coordinates nonzero similarly. Thus these conditions coexist on the product of irreducible GL groups. Each motif's transverse path may be transported by its transform and a shared parameter η. The same global C0 new marks, x0, and three new x factors are retained in the combined actual B,C decomposition; t_k variables are per block while the five F_0 variables are common. Incoming graph edges remain exactly local to each motif; the scaled input rows kill every paired-block variable in all motifs, the SAME global rows kill the five common variables, and the target residuals kill each t_k as before. This proves all m≥5, no extrapolation.

Small strict cases are m3,4. For m3, (a,b,c;r)=(3,7,11;13), d=ab−r−(a+b−2)=0; the already established actual grouped basis/general unbalanced-edge fixed-rank theorem gives full span. For m4, (3,9,13;16), d=1; the earlier independently audited exact codim-one theorem (three-factor near-unbalanced conormal band) gives expected rank at this r for every c. Widths b≤5 here lie outside the strict critical region and are covered by known unbalanced theory as appropriate. Thus all odd-b gap4 ceilings in the strict region are proved, subject to audit of this note. Combined with previous odd floors and audited even floors/ceilings, this would complete the whole a3 gap4 strip, not all a3 or AOP.

## 6. Exact raw certificates and lift

AOP-2-A3-Gap4-Odd-Ceil-Motif-Exact-Raw.json (12,864 bytes), AOP-2-A3-Gap4-Odd-Ceil-Motif-Replay.js (4,694 bytes), both saved. Deterministic literal replay over GF1009 executed twice; all input t, v, y, f where needed, edge lists/pivots, source matrices, incoming and width-one extra vectors, and all final pivots preserved. Results:
    m0    edges  edge-row rank   target degree+1 rank
    5      10      10                  5
    6      15      13                  6
    7      14      14                  5
    8      16      16                  5
    9      18      18                  5
For size6, edge differential rows need not be jointly independent, as explained in §2; each individual is nonzero. Sizes7..9 all nonedges broken, edge differential full rank. Every source rank4, every target required rank achieved, and global shared-variable checks pass. All use seed901 originally, but raw replay requires no search. The exact rational lift of first-order edge data uses the archived pivot solve and free-coordinate lifts for m7..9; all other asserted nonzero minors are rational in actual t,v,y with unit denominators mod1009. The conic identities at clique seeds are literal at complex points X(t); the only use of IFT establishes genuine complex paths with exact incident/nonincident equations, as in the audited even-width proof.
