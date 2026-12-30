# Simultaneous physical first/last-axis reserve with true corner fill

30 December 2026 JST. PAPER theorem, exact extension of the nonintegral-base pivot/actual quotient repair. All original physical factors remain separate; the simultaneous A/C change does not create an imaginary tangent in the corner.

## Statement

Use lower true three-factor mixed all-q theorem (a0,k,c0;p0) with p0>k fractional, k≥2, and now assume BOTH a0,c0≥p0+1. The approved arbitrary-width local theorem p0≤min(a0,c0) suffices for this particular lower input. Retain all chosen lower theorem gates. Define h=ceil(p0/k), κ=p0−k(h−1), e=k−κ in [1,k−1].

Append arbitrary physical extra factors D_j, P=∏d_j, H=Σ(d_j−1). Let A_base=a0 k c0−p0(a0+k+c0+H−2)≥0, Q_A=floor(A_base/k), t0=A_base−kQ_A. Increase TWO actual physical dimensions to a=a0+u,c=c0+v with u,v≥0, U=u+v≥1. Put

    f=floor((t0+Ue)/k), t=t0+Ue−kf,
    Q=Q_A+u(c0−h)+v(a0−h)+uv+f.

Require t0=0 OR t=0 OR 1≤f≤U−1, exactly as the one-axis nonintegral-base gate with U replacing u. Then for the full enlarged arbitrary-order physical format, r=P p0 true own full tangents plus ANY q external simple pure radial across all non-B physical factors times B_k have actual generic rank min(P a k c, rD+kq), D=a+k+c+H−2. For every t0, sufficiently large TOTAL U satisfies the gate (Ue≥k−t0,Uκ>t0). There is no aspect-ratio gate on u,v separately.

Exact arithmetic:

    a k c−p0D=A_base+u(kc0−p0)+v(ka0−p0)+kuv
               =kQ+t.

## Physical construction, adapting the prior nonintegral-base proof

Split A=A′⊕A_res, C=C′⊕C_res of dims (a0,u),(c0,v). Coordinate-split the extra physical factors into P word lines. Own p0 full marks per word all have A in A′, C in C′. In every word use Q_A external B-full labels in A′×C′. As in §2 of `AOP-2-ArbitraryOrder-PhysicalFirstAxisReserve-NonintegralBase-PivotAndActualQuotientRepair.md`, this base component also receives H p0 simple tensors from neighboring owners, leaving true conormal dim t0. A common generic actual x′∈A′,z′∈C′ B-full evaluation is injective on that space because Q_A+1 local labels and the SAME simple neighbors fill. Actual owner permutation gives full-spark restriction of this evaluation plane U′ to every t0-subset among own B labels. Require also actual p0 owner A vectors independent along with x′, and owner C vectors along with z′, within each word; these are nonempty opens since a0,c0≥p0+1. The same finite common-open argument applies.

The true span/decomposition by physical A/C blocks is:
* A′⊗B⊗C′: the local base component just described;
* each A_res coordinate axis times B⊗C′: own A-arm B,C′ pure constraints, p0 in that word;
* each C_res coordinate axis times A′⊗B: own C-arm A′,B pure constraints, p0 in that word;
* A_res⊗B⊗C_res: NO own tangent constraints (one physical factor changes at a time), and no neighbor simple contributions.

Fill the entire last corner in each word with uv actual B-full fibers at the coordinate A_res/C_res pairs. They are true external labels and exactly span the corner. No inferred diagonal tangent.

For each A-reserve axis use c0−h external B-full labels with C′ factors in the kernel of a private onto F_i:C′→C^h. As in the prior theorem, prescribe F_i on the fixed p0 owner C′ vectors and common z′ (independent), assigning κ selected first-B-basis owners to last C^h column and h−1 groups of k others to the other columns, and z′ to the last coordinate. This gives arbitrary desired coordinate e-plane in the actual first-k B dual basis as the axis conormal evaluation image at common z′.

For each C-reserve axis use the EXACT symmetric construction: a0−h external B-full labels with A′ factors basis of kernel of a private onto G_j:A′→C^h. Prescribe G_j on the independent actual p0 owner A′ vectors and x′, assigning the desired κ first-B-basis owners to last column and the other groups to full B columns; x′ goes last. This actual conormal evaluated at common x′ gives any desired coordinate e-plane in the SAME actual B dual basis. The F_i and G_j are all independently choosable on fixed generic owner vectors, no overlapping constraint beyond their own reserve axes. No disjoint private coordinate windows needed.

Thus remaining domain in a word is exactly the base evaluation t0-plane U′ (actual graph in any pivot J of size t0) and U=u+v separate coordinate e-plane variables, with corner zero.

## Actual mixed rows and global repair

Use the same pivot allocation proof §§4–5 of the prior source, now with U reserve axes and f,t as above. For each desired high set S_v size t, choose pivot J disjoint S or containing S^c as appropriate; n_b=f+1_(b∈S)−1_(b∈J) between 0,U. Allocate U coordinate e-planes with these counts by cyclic row assignment of each coordinate's n_b copies. Implement them by the actual F_i,G_j kernels just described.

The f mixed external B-full labels and one prospective extra evaluation are genuine A,C pure factors of the form

    A_ℓ=x′+Σ_(i=1)^u α_(ℓ,i) e_i,
    C_ℓ=z′+Σ_(j=1)^v β_(ℓ,j) f_j,

where e_i,f_j are reserve bases in A,C. Consequently evaluations on the remaining conormal are exactly:
* base U′ weight 1;
* A-reserve planes weights α_(ℓ,i);
* C-reserve planes weights β_(ℓ,j).
The bilinear cross terms e_i⊗f_j land in the ALREADY FULL corner and vanish in conormal. Thus the actual coefficient matrix has first column all 1 and other U entries independently variable per row. Choose f+1 rows with all allowable submatrices maximal rank: each determinant a nonzero polynomial even with first col 1 (pick a rectangular Vandermonde, or choose that column and the other independent variables). This is a direct physical realization of the same full-spark matrix required in the pivot proof, not an assumption of extra independent corner coefficients.

The first f rows leave true codim t per word by the exact pivot/nonpivot graph elimination. The last row evaluation injects it into precisely the prescribed coordinate t-plane S_v (low pivots zero, all collateral either zero or confined to high coordinates). This last pair (A_*,C_*) is COMMON across words. Baseline external label count is Q per word (with all corner labels explicitly counted).

Choose balanced S_v over words, use common (A_*,C_*) for q′ further actual external fibers and independently variable genuine pure extra-factor labels. The weighted evaluation rank min(kq′,Pt) is a nonempty open on the actual first-k B bases and extra-factor labels (witness aligned standard bases and pure coordinate subset spanning), hence intersects base A′/C′ rank, pivot, and owner independence opens before selecting private F_i,G_j kernels. Thus all actual counts are realized with no incompatible specialization. At q=P Q+q′ the true rank meets min(ambient,rD+kq), and deleting external labels from the baseline proves all smaller q.

## Scope

This consumes a lower true local all-q theorem with BOTH a0,c0≥p0+1, nonnegative A_base, exact finite f gate. For example lower a0=c0=p0+1 uses the approved width-any local mixed theorem and often A_base≥0 for not-too-large H (verify inequality, not automatic). For fixed p0,k,H respecting that base gate, every sufficiently large combined growth u+v is covered and no constraint on the ratio of the physical first/last growth is imposed. This supplies an arbitrary-order local all-q theorem in wide physical side dimensions and can feed the exact unit-radial room global block composition. It does not handle arbitrary p0/r or all AOP, and does not resolve the extreme f=0 or f=U with both residues >0. No Lean/H3 changes.