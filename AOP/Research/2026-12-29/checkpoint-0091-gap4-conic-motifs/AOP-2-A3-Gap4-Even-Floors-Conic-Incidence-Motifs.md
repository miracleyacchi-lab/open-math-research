# Complete even-b a3 gap4 critical floors via genuine conic-incidence motifs

30 December 2026 JST. New characteristic-zero proof, subject to independent audit. It uses ten fixed small rational first-order certificates (motif sizes 10 through 19), not a width scan or independent abstract normal spaces. No Lean or literature-priority claim. Companion AOP-2-A3-Gap4-Physical-Block-Five-Variables.md gives exact original tangent reduction. This note completes that matrix for every m≥10. The earlier exterior-rank-four and cyclic-DFT attempts are unnecessary.

## 1. Recall exact physical matrix

Let b=2m,c=2m+4,r=3m+2, and decompose B into m width-two blocks, C into m width-two blocks plus C0=C^4. In block j use three actual base marks with A basis P_j, B marks (1,0),(0,1),(1,1), C marks e_j1,e_j2,e_j1+e_j2+v_j where v_j=(α_j,β_j,1,τ_j) in C0. The common radial annihilator W_j⊂A*⊗B_j* has local coordinates with row covectors (y₂,y₁,y₁−y₂), in the P_j A basis. For x with all local coordinates u=P_j^{-1}x nonzero, its foreign normal line is
    n_j(x)=(1/u₁,−1/u₂,1/u₃).
Let N_jk be the matrix of three such actual normal columns for the A factors P_k. When all N_jk invertible (j≠k), the exact old conormal component F_j:C→W_j is determined freely by F_j on C0 annihilating v_j: for native j its two other C coordinates vanish; for k≠j,
    F_j(e_kh)=−Π_jkh F_j(v_k), h=1,2, Π_jkh=N_jk E_hh N_jk^{-1}.
This is the direct solution of the three foreign line constraints; native projected pair tangents fill their Q_j=W_j*. The old conormal dimension 9m matches the expected independence count.

Add two genuine marks with fixed distinct first factors x¹=(1,0,1), x²=(0,1,0), last factors e1,e2 in C0, and arbitrary B components y_j^l. Their B arms reduce each F_j to five variables:
    F_j(e_l)=λ_jl n_j(x^l), l=1,2,
    F_j(e4)=u_j∈W_j,
    F_j(e3)=−α_j λ_j1 n_j(x¹)−β_j λ_j2 n_j(x²)−τ_j u_j.
For ℓ_j^l(w)=w(x^l,y_j^l), the remaining ordinary C-arm constraints have four rows at target k:
    Σ_{j≠k} ℓ_j^l Π_jkh H_jk=0,
    H_jk=(α_k−α_j)λ_j1 n_j(x¹)+(β_k−β_j)λ_j2 n_j(x²)+(τ_k−τ_j)u_j,
    l,h∈{1,2}.
There are also ten global rows: for each l, three C0 evaluations (at e_{3−l},e3,e4) and two A evaluations (x^l is automatic; test vectors e0,e1 for x¹ and e0,e2 for x² using the standard 0-based A basis). This is exactly a (4m+10)×5m matrix. Full row rank yields true affine conormal dimension m−10=3bc−r(b+c+1). No formal assumption is made on generalized normals.

## 2. Reciprocal-normal edge poles are actual conic incidence

If P_j and P_k are A bases with all entries of P_j^{-1}P_k nonzero, the condition det N_jk=0 is precisely that their six actual projective points lie on a conic. In the P_j basis a conic through its three coordinate points is Q=a X₂X₃+b X₁X₃+c X₁X₂. Evaluating at a foreign P_k point with local vector u, and dividing by u₁u₂u₃, gives (a,−b,c)·n_j(u). This gives an invertible change of quadratic-coordinate columns and nonzero row scalings relating the six-point quadratic-evaluation determinant to det N_jk. Thus the simple-zero property of the two determinants agrees when the factors are nonzero. In particular the pole relation is symmetric in j,k.

If six points are distinct on a smooth conic, its quadratic equation is unique up to scalar (restriction of any other conic to a smooth parametrized conic is a polynomial of degree at most four, and six roots force it zero). N_jk then has rank2; any two of its columns are independent because coordinate reciprocal is a birational nonzero-coordinate inversion. Its right kernel vector p_jk has all three components nonzero, and its left null q_jk is exactly the conic's cross-coefficient vector (a,−b,c) in P_j coordinates.

For a smooth one-parameter transverse perturbation η with det N_jk having a simple zero, standard adjugate shows η N_jk^{-1}→nonzero scalar times p_jk q_jk^T (view q_jk as row). Hence
    η Π_jkh→nonzero scalar times n_j(P_k e_h) p_jk,h q_jk^T.
The scalar is common to h=1,2 and both l; it may depend on the directed edge. The two l and two h outputs are therefore one rank-one column response to the single source functional q_jk(H_jk), with four-coordinate target vector
    w_jk=(p_jk,h ℓ_j^l(n_j(P_k e_h)))_{l,h}.
These are actual conic poles of the true physical matrix; no auxiliary unrelated normal maps.

## 3. Create a fixed degree-four graph by characteristic-zero implicit functions

One motif has m0 vertices (m0=10,...,19). Choose the fixed 4-regular simple graph on cyclic indices 0,...,m0−1 joining distance 1 or 3. Begin with each P_j consisting of three distinct points X(t)=(1,t,t²) on the common smooth conic Q0=X₀X₂−X₁², with all 3m0 nodes t distinct. Then every P_j invertible, every cross local entry nonzero by Lagrange interpolation (P_j^{-1}X(t) has coordinates the quadratic Lagrange values at the own triple), and each reciprocal cross matrix N_jk rank2 for all j≠k.

Vary only the third coordinates of these actual A factors: X_i=(1,t_i,t_i²+δ_i). For each graph edge jk let f_jk(δ) be determinant of the six-point quadratic-evaluation matrix on its six distinct nodes. At δ=0 its rank is five, since the evaluations of 1,t,t²,t³,t⁴ are independent and exactly one quadratic vanishes. Its differential in a direction f=(f_i) is nonzero scalar times the six-point compatibility row
    Σ_{i∈I(jk)} f_i / ∏_{h∈I(jk),h≠i}(t_i−t_h).
Indeed the unique left relation on the Vandermonde columns is the displayed row, and the derivative of Q0(X_i) equals f_i. Equivalently this row vanishes iff the six values −f_i admit a polynomial R_jk(t) of degree≤4. Use this polynomial as a quadratic R_jk(X)=r0 X₀²+r1 X₀X₁+r2 X₁²+r3 X₁X₂+r4 X₂², with no X₀X₂ term.

For every motif the companion exact GF1009 certificate verifies:
(i) the 2m0 edge compatibility rows have rank 2m0;
(ii) a kernel vector f of these rows pairs nontrivially with every nonedge compatibility row.
These are rational nonvanishing assertions, with exact lift: take the displayed t_i as distinct integers, lift the free coordinates of the recorded modular kernel f to integers, and solve the literal rational edge system using the nonzero minor on the recorded pivot columns. It has all denominators units modulo 1009 and its solution reduces to the archived f. Consequently all edges vanish exactly at the first-order level over Q, all nonedges have nonzero first-order evaluation, and all edge quartic interpolants R_jk are honest rational polynomials.

The complex analytic implicit-function theorem now yields an analytic curve δ(ε) with δ(0)=0, δ'(0)=f, and f_jk(δ(ε))=0 identically for every graph edge: the constraint map has full differential rank 2m0, and f is in its tangent kernel. For sufficiently small nonzero ε all nonedges are off the conic incidence divisor by their nonzero first derivative; all basis determinants and relative nonzero coordinates persist. Each edge has a unique smooth conic close to Q0, because the rank-five evaluation minor persists and the smooth conic condition is open. Normalize its X₀X₂ coefficient to 1. Its exact Taylor expansion is Q0+ε R_jk(X)+O(ε²), since evaluating gives f_i+R_jk(t_i)=0 and the five remaining quadratic monomials of the selected normalization span the degree≤4 values. All edge determinant differentials remain independent at sufficiently small ε by the same Jacobian minor.

## 4. Leading source kernel at the conic graph, with correct first-order normalization

For the source j, its four distinct neighboring targets k in the graph have the four linear functionals q_jk(H_jk) of its five variables. As ε→0 all q_jk share q0_j, the cross-coefficient vector of Q0 in the old P_j basis (with sign on the middle component). Explicitly, with own t=(s₁,s₂,s₃),
    q0_j=((s₂−s₃)²,−(s₁−s₃)²,(s₁−s₂)²).
The two new x¹,x² lie off Q0 and have nonzero local coordinates, so a_j=q0_j(n_j(x¹)), b_j=q0_j(n_j(x²)) are nonzero (also directly checked in the certificate). Write Δα=α_k−α_j, Δβ=β_k−β_j, Δτ=τ_k−τ_j.

At ε=0 the four functionals factor through three variables (λ1,λ2,q0_j(u)), with 4×3 coefficient matrix M_j row (Δα a_j,Δβ b_j,Δτ). Certificate verifies rank3. Thus any limiting null vector has λ1=λ2=q0_j(u)=0. The difference of true edge q_jk from the cross-coefficient vector of Q0 in the CURRENT moving P_j basis, at order ε, is q'_jk, the cross-coefficient vector of the rational R_jk in P_j(0). This statement absorbs the derivative due to moving P_j into one common term independent of neighbor; Q0 need not vanish on individual moved basis points to define its cross coefficients. The checker computes q'_jk exactly from R_jk via polarization, with the same middle sign.

Define N_j as the 4×3 matrix with row Δτ q'_jk; notation here is for the source derivative matrix only, not the earlier matrix of three normal columns. Let w_j be any nonzero left null row of M_j. The certificate proves the two rows q0_j and w_j N_j are independent. Hence take u_j^0 a nonzero generator of their common 1-dimensional null. The system
    M_j (λ1^(1),λ2^(1),γ_j)^T=−N_j u_j^0
has a unique solution, exactly checked; compatibility follows from w_j N_j u_j^0=0.

To justify all first-order conclusions, choose a fixed complement to ker q0_j along which q0_j=1. Decompose u into its two coordinates on ker q0_j plus one common coordinate along the complement; replace the complement coordinate by the value γ= qbase_j(ε)(u), where qbase_j(ε) is the cross coefficient vector of Q0 in the CURRENT moving P_j. This is analytic and invertible near ε=0 (the qbase derivative is common to all four rows). Restrict to λ_l=ε λ_l^*, γ=ε γ^*, and normalize a nonzero coordinate of the candidate u_j^0 in ker q0_j. Divide the four exact input equations by ε. The limiting equations in λ1^*,λ2^*,γ^* and the one remaining u-coordinate are precisely M_j times the first three variables + N_j times the u-coordinate vector. Their 4×4 Jacobian is invertible: M_j rank3 and w_j N_j nonzero on ker q0_j, with kernel generator u_j^0 having the chosen normalized coordinate nonzero. The normalized exact linear system therefore solves analytically for small ε, proving the actual input rank4 and a unique actual kernel line with
    u_j→u_j^0, λ_jl/ε→λ_l^(1).
This avoids any unproved claim about the generic geometry or derivatives of independently fabricated normal planes. It preserves the literal source variables from §1.

## 5. Four incoming edge outputs and ten global rows

At the initial common conic ε=0, for each target k and each neighboring source j the checker evaluates the true reciprocal basis N_jk, a nonzero right kernel p_jk, and the four-coordinate vector w_jk of §2. Their column matrix of four neighbors is rank4, verified for every vertex and every motif. Rank2 of N_jk and all nonzero components of p_jk are separately checked. These columns therefore remain independent along the actual curve ε near zero, by continuity in kernel pivot charts. (Geometric intuition only: using quadratic Lagrange coefficients, normal line n_j(X(t)) is proportional to the local vector with coordinates p'_j(s_i)(t−s_i), so output column entries are affine functions of target t times common nonzero weights; y_j choices control their coefficients.)

Restrict the ten exact global row functionals of §1 to the direct sum of the actual source-kernel lines from §4, with the indicated normalized generators. For each l, scale the C0 row at e_{3−l} and the two A rows by 1/ε. Leave the other two C0 rows unscaled. Their limiting values at source j are exactly:
    e_{3−l}:  λ_{3−l}^(1) ℓ_j^l(n_j(x^{3−l}));
    e3:       −τ_j ℓ_j^l(u_j^0);
    e4:       ℓ_j^l(u_j^0);
    A-test h: λ_l^(1) n_j(x^l)(X_test,h,y_j^l),  h=1,2.
All x,y,n,ℓ factors in these expressions are the actual common-conic factors at ε=0. The first-order λ normalization and the two unscaled u limits were proved in §4; no derivative of ℓ or n survives because the associated λ vanishes at ε=0. Exact 10×m0 matrix of these entries has rank10 for every motif. Thus for sufficiently small actual nonzero ε all source ranks, output ranks, global rank10, and genuine conic-incidence/nonincidence open conditions coexist. Fix such a motif at that ε.

## 6. Transverse edge-pole gluing gives actual full matrix

At the fixed motif, choose a fresh one-parameter perturbation η of the actual A basis factors (the third-coordinate family suffices) transverse to every graph-edge determinant. Existence follows from the retained full rank of the edge differential; alternatively one generic derivative avoids the finite kernel hyperplanes. For sufficiently small actual η≠0 all pair N_jk invertible. Assemble the exact original physical matrix of §1 for these actual factors, and multiply only its 4m0 ordinary rows by η before taking η→0. By §2, nonedge terms vanish and each directed edge contributes its rank-one residue to the target. The common scalar per edge is nonzero and does not alter any rank. At each target the four incoming vector matrix is invertible by §5; thus the leading ordinary rows are equivalent to all 4m0 individual directed-edge input equations. For each source the four equations rank4 by §4. The kernel of the whole leading ordinary row matrix therefore is exactly the direct sum of its m0 source-kernel lines. The unscaled ten global rows have rank10 on that kernel by §5. Consequently the leading combined (4m0+10)×5m0 matrix is onto. A nonzero full-row minor persists for sufficiently small nonzero actual η. The matrix then is precisely the true physical tangent matrix reduction, proving the expected floor. Analytic functions are used only for a characteristic-zero existence argument via genuine nonzero minors and IFT; no finite-field-only exceptional geometric solution is promoted.

## 7. Disjoint motifs and all even widths

For any m≥10 write it as a sum of integers in {10,...,19}: write m=10q+s, 0≤s≤9, use one motif of size10+s and q−1 additional size10 motifs. All motifs use the SAME fixed new A factors x¹,x² and same common C0 coordinates/new z¹,z². Choose their actual internal physical parameters as in §5, before the transverse η deformation. Apply independent generic GL(A) transformations to the old A bases of each entire motif, keeping x¹,x² fixed. The required internal source rank4, incoming output rank4, and residual global rank10 are nonempty rank-open conditions on each GL transform (true at identity), and simple rank/nonzero-coordinate conditions likewise persist. Application of any such transform preserves its exact internal conic-incidence graph and transversality of an available perturbation path. For any cross-motif pair, the independent GL freedom can move one A basis to an arbitrary general basis while keeping the other fixed; its six points are generically NOT on one conic. Hence all cross nonincidences, nonzero relative coordinates and old/new general x coordinate conditions are nonempty opens and coexist on the product of motif GL groups. No new constraints between unrelated motifs are imposed by choosing these transforms.

Now combine the literal blocks in one larger B,C and use a single transverse η perturbation (use each motif's chosen transverse family after its GL transform, parameter η shared). No cross edges acquire a pole. The leading ordinary rows split motif-wise with rank4m, and their kernel is direct sum of all source lines. The global ten rows have rank10 already on any one motif's lines (the same literal global C0/A tests, all other source variables zero); hence rank10 on the full kernel. Nonzero actual minor then holds for the enlarged matrix. This proves every m≥10, including perfect m10 directly.

For strict even b=2m and gap4 c=b+4, the numerical difference N−(3m+2)(b+c+1)=m−10. For m≥10 the critical floor is r=3m+2. For smaller m in the strict range the floor is r=3m+1, the already accepted even-b gap3 floor at c−1. Increasing only C by one coordinate preserves independence with the same r marks: retain the old C coordinates; the added r C-arm directions are the independent radial AB products tensored with the new basis vector. The old rank was independent, and radial independence is a simultaneous generic open, so the new dimension equals r times the new tangent dimension. Unbalanced small widths are covered by the existing exact theorem, not by extrapolating this strict-range statement.

Thus, conditional on independent audit of these ten fixed motif certificates and the above proof, the even-width gap4 floors are all established. Combined with separately established even-width gap4 ceilings, every rank in that even-width gap4 strip has expected dimension in the strict critical region. This note DOES NOT establish the odd-width gap4 ceilings or full AOP.

## 8. Exact reproducibility

Raw inputs and all computed data are split into AOP-2-A3-Gap4-Conic-Motif-Exact-Raw1.json (sizes10..14, 29,380 bytes) and ...Raw2.json (15..19, 41,505 bytes). The independent literal replay script AOP-2-A3-Gap4-Conic-Motif-Replay.js uses exact GF1009 arithmetic, loads the supplied inputs (no random search needed), recomputes every edge row and pivot, nonedge condition, quartic and source matrix, all output and global ranks, and compares every raw field. Executed twice, including literal replay with raw input:
    m0  10 11 12 13 14 15 16 17 18 19
    edge compatibility rank  20 22 24 26 28 30 32 34 36 38
    all target ranks4, all source M rank3 and two residual rows rank2, global rank10.
Seeds are 901 except size16 uses 902; raw replay is deterministic and does not require these seeds. Underlying rational lifts and IFT exactly explained in §§3–6; all nonvanishing rational matrix assertions lift because denominators and tested minors are units mod1009. No claim that arbitrary modular conic configurations solve characteristic-zero polynomial conditions. This finite set proves arbitrarily large sizes by the graph topology and gluing, not by extrapolation.
