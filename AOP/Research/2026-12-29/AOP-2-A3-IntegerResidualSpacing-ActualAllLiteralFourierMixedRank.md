# Actual a=3 unequal Fourier mixed seam: integer residual spacing and ALL literal rows, both signs

30 December 2026 JST. This is a complete true tangent-rank theorem within a new arithmetic gate, not the general unequal-chain conjecture. It uses the prior actual conic Gale reduction, unequal Fourier short/long-chain baseline, global kernel/last moment dominance, and pure private-source-pole matroid freedom preserving all literal rows. The weighted-cycle resolvent and its positive eigenrow convention are consumed exactly; no finite format scans.

## 1. Exact hypotheses

Use the previous unequal Fourier notation:

    b,c <= r <= 2b,2c;
    p0=r-b=k u+h, u=2b-r, k>=1, 0<h<u;
    q0=r-c, v=2c-r, k q0<v<(k+1)q0;
    Δ=v-k q0,  q0=NΔ+R,  N>=1, 0<R<Δ;
    s=Δ-R, z=u-h=h(N-1)+m, 1<=m<=h.

Here s short chains (N-block), R long chains (N+1-block), z short source groups, h long target groups. Each source group has ℓ0=2k+1 physical labels, each target group ℓ1=2k+3. Thus the complete physical label count is
    r=ℓ0 z+ℓ1 h.
Set P=k+1, L=P+2,
    D0=(L-1)N+1,  D1=D0+L-1.
The Fourier chain starts and lengths use these exact integers, with
    r=D0 s+D1 R.

Take k0=floor(s/R), s*=s-k0 R. Impose

    s*>0,  R=g s* for some positive integer g,
    s*>=ℓ1,  g<=D0,
    H0=h-m-k0 m>=0,
    z>=m(ℓ1+k0+g).

Then the TRUE expected tangent rank at the literal rank r follows (both under- and overabundant). These hypotheses are genuine; no inference to other unequal chain spacing.

## 2. Baseline W kernel, free left channels, and the literal row shapes

The prior actual global W lemma gives generic K_A (short kernel) of dimension m, with coordinate rows ℓ'_j ∈ (C^m)^* at source groups, generic up to common GL. Its actual long W coker C_A has dimension h-m. Thus baseline residual after W is C^m⊗C^s (one common m-vector per short Fourier chain), and its W-only coker is C_A⊗C^R.

We use the prior pure-channel freedom theorem with k0+g independently selectable extra Q poles. The displayed redundancy gate z>=m(ℓ1+k0+g) gives arbitrary joint left coefficient maps at all these poles while preserving ALL baseline target literal maps on the WHOLE W kernel. Its full proof used private actual rational source pivots and matroid union, not independent fictitious left variables. The resulting W derivative is Σ A_l⊗R_{ξ_l}, with true right matrices. Initially work in the independent left coefficient space for a rank-open witness; generic actual lift is taken afterward.

For any residual coefficient vector (a_μ) in C^m per short chain, let
    F(t)=Σ_{μ short} a_μ t^{-e_μ} ∈ C^m.
At a physical source label i in group j, its own literal equation is a nonzero scalar times ℓ'_j(F(t_i)) (the previously established α nonzero). At a target label i in target group H, varying the actual pure pair coefficients B_{H,j} (with ordinary η fixed) changes its literal row by
    Σ_j B_{H,j} c_{H,j}(i) ℓ'_j(F(t_i)),
where each c_{H,j}(i) is nonzero on the common generic baseline pole open, by the prior actual pure-diagonal coefficient lemma. For one individual target label the increment can therefore be ANY form on C^m, since the ℓ'_j span it. The same B_{H,j} for different labels of one group must of course be respected. We will only require simultaneous rank conditions one residue class at a time, where at most one label of each group appears. The ordinary target literal background is fixed and harmless because these are arbitrary linear increments on the relevant component.

## 3. Base W evaluations and exact remaining support

Choose k0 independent left maps into mutually disjoint m-dimensional output-coordinate blocks of C_A (possible since H0>=0), each coupled to a generic right pole ξ_l. Ignore their remaining H0 output coordinates. Arrange the chain order as R long chains, each followed by k0 or k0+1 successive short chains. The long indices with k0+1 short chains are

    J={0,g,2g,...,(s*-1)g} ⊆ {0,...,R-1}.

This gives exactly s short chains. The right matrix at each pole factors by an invertible long-row matrix through segment polynomial evaluation at ξ_l^{-D0}. Within a segment of ℓ consecutive short starts, its coefficient polynomial has degree<ℓ, and k0 independent evaluations impose divisibility by the COMMON monic
    F_base(X)=∏_{l=1}^{k0}(X−ξ_l^{-D0});
for k0=0 this is 1. Distinct inverse powers and avoidance of all physical inverse powers are nonempty generic conditions. Segments of length k0 vanish; each remaining segment j∈J has polynomial F_base(X) times one free vector a_j∈C^m. This is an exact kernel identity, not approximation. The base maps have full row rank k0 m R, and after their elimination the remaining W rows are H0 R.

In this residual the physical vector polynomial at a label is
    F(t_i)=F_base(t_i^{-D0}) Σ_{j∈J} a_j t_i^{-e_j-D1},
where e_j is its long-chain start and e_j+D1 the first short start in that segment. All factors F_base(t_i^{-D0}) are nonzero. Long-start gaps equal G0=D1+k0D0 unless j∈J, in which case they equal G0+D0. Consequently with j=gn we have
    e_{gn}+D1=e_0+D1+n(gG0+D0),
and the period identity is
    r=R G0+s* D0=s*(gG0+D0).
This exact arithmetic is what makes the actual literal constraints compatible with the next W specialization.

## 4. Right weighted-cycle specialization and constant left kernel

Use g remaining poles. As in the prior weighted-cycle resolvent, at a right specialization ξ_l^{D0}=q (one common generic nonzero q, distinct ξ_l), their u_l=ξ_l^{G0} are distinct because gcd(D0,G0)=1 and g<=D0. All forbidden poles, physical roots, previous base inverse powers can be avoided by generic q. Their common eigenbasis is the weighted cyclic shift eigenbasis, with positive τ^j monomials after fixed nonzero column normalizations. Multiplication by the common reciprocal denominator makes the remaining derivative exactly arbitrary H0-by-m matrix polynomial P(τ) of degree<=g-1 acting on support J modulo τ^R−q^{s*}. Fixed nonzero column scales from the eigenbasis and base polynomials may be absorbed by an invertible scalar per residual segment; they do not change the constant-left-subspace identity below.

Since J consists of every g-th site, the support shifts J+d for 0<=d<g are DISJOINT and partition the entire R-cycle. No wrap is even needed with this representative. The W equations are therefore equivalent to
    P_d a_j=0 for every d,j,
where P_d (0<=d<g) are independently arbitrary H0-by-m matrices. Pick their vertically stacked gH0-by-m matrix to have full min(m,gH0) rank. Its kernel is a fixed subspace T≤C^m with
    t=dim T=max(0,m−gH0).
Thus the actual residual W kernel is EXACTLY T⊗C^{s*}; W rank on this residual is min(m s*,H0 R). The case H0=0 is interpreted as no further W rows and T=C^m. The case t=0 has no remaining literal problem, so below assume t>0. Constant-left kernel holds in the ORIGINAL physical segment coefficients, because all conjugating input normalizations are nonzero scalar per segment, not a mixing of their left coordinates.

## 5. Consume ALL actual source and target literal equations

Let t_i=ω^i be the physical r-th roots with primitive ω. In the remaining kernel each a_{gn} lies in T. By §3 the common vector evaluations, after dropping nonzero scalar factors, are
    V_i=Σ_{n=0}^{s*-1} a_{gn} (t_i^{-(gG0+D0)})^n ∈ T.
As r=s*(gG0+D0), the evaluation parameter is a primitive s*-th root raised to i. Therefore V_i depends only on i modulo s*. The s* distinct residue values are independent coordinates on T⊗C^{s*} by invertible ordinary DFT. Each residue class comprises EXACTLY r/s* physical labels. Every source/target group was chosen on a consecutive physical root arc and has at most ℓ1<=s* labels. Thus in a single residue class at most one label of each physical group occurs, including wrap (s* divides r).

Fix one residue class. Generic ℓ'_j restricted to the fixed subspace T give independent source forms up to rank t for the distinct source groups appearing in this class. This is a nonempty open: the generic Grassmann-coordinate chart permits arbitrary full-rank coordinate matrix ℓ', each restriction map onto T*, and any designated at most t rows can be chosen independent while retaining total rank m. At each target occurring in this residue there is just ONE label of that target group. Its actual pure increments from §2 span T*, since every c_{H,j}(i) is nonzero and ℓ'_j span (C^m)^*. Hence independently for each such target choose its increment so that the overall forms at this residue have rank min(t,r/s*). This choice is compatible with arbitrary ordinary literal background. It proves a nonempty rank-open in the ONE COMMON source-kernel/target-pure parameter space for this residue. Different residues can use different witnesses; finite intersection gives simultaneous full rank for every residue on a common generic open (no independent choices of B_{H,j} per label asserted). The forms are evaluated at independent DFT coordinates V_i, so total actual literal rank on the exact W derivative kernel is
    s* min(t,r/s*)=min(t s*,r).
All source and target literal rows, not a selected subset of fictitious equations, were included.

Combining §3, §4 and this literal rank shows the stacked map consisting of W DERIVATIVE and baseline literal maps on the original W-kernel has rank
    min(m s, (h−m)R+r).
Indeed after base rows the residual has m s* columns; if m<=gH0, W injects. Otherwise its W rank is gH0 s*=H0R, remaining columns (m−gH0)s*, literal rank min(remaining,r). Add k0 m R base rank. This is maximal in either signed orientation.

## 6. Lift to exact actual tangent rank

The common-q right specialization was used solely as a witness for a nonzero maximal minor of the stacked map with arbitrary left matrices. That nonzero minor persists in the full independent extra-pole/left/coefficient parameter product. The actual pure-left freedom theorem holds on generic jointly chosen extra poles and actual kernel-coordinate ℓ', not asserted on the equal-q specialization. Its nonempty rank-open intersects the stacked-minor open, with all required earlier baseline/pole/evaluation opens. We then realize these desired left maps by actual pure additions preserving every baseline literal row; scale these added pure choices by an auxiliary τ, still preserving literal and W baseline exactly. The actual Q derivative on the fixed W-only coker has form D_background+τ D, where D is the chosen maximal-channel derivative; prior exact derivative proof eliminated moving source lifts and target projection terms for the pure direction. Its maximal minor on the baseline literal-free domain follows by leading τ coefficient. Choose finite generic τ and then finite generic nonzero additional-Q perturbation.

For clarity, baseline literal rank itself need not be r in the column-full orientation. If the stacked map above is injective, the W derivative is injective on the kernel of all literal rows, giving the needed additional rank regardless of literal coker. If the stack is onto, the baseline literal map is onto r rows and the W derivative onto its W-only coker after literal restriction. The source own short L+literal rank has its earlier exact full-row proof, valid here since s>=s*>=ℓ1, and each source/target unperturbed L rank is locally constant on the prescribed charts. Hence ordinary Schur complement gives the true maximal mixed transfer rank in either orientation. The earlier genuine free-X perturbation connects this to the maximal conic Gale augmented matrix M; then the actual conic parameter and exact conic Gale criterion yield the literal original expected affine tangent-space rank min(3bc,r(b+c+1)).

This theorem is a complete rank assertion only under the exact §1 hypotheses; it is not the general a=3 rectangular result. In particular noninteger R/s*, insufficient pure-channel redundancy, or other Gale signs/allocations remain untouched.
