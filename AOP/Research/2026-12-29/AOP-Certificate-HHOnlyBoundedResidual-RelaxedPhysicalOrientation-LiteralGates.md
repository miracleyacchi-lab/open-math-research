# Exact relaxed orientation of HH-only bounded transverse residual theorem

This is a scope-only addendum to AOP-Certificate-ActualTransverse-HHOnlyPacking-BoundedResidual-ExactGates.md. The hypotheses p≥q and a≤b in its opening convenient large-width regime are NOT used in the physical graph, motion, detector or rank proof once the literal packing inequalities are imposed. Hence the following relaxed statement is valid also p<q and/or a>b after whichever physical A/B exchange gives the displayed virtual orientation. It does not use the optional automatic hole estimate dependent on p≥q.

Fix any actual physical core W of dimension M with w the sum of projective dimensions and C=w−1≥1. Have actual vector widths a,b (no ordering) and rank r with true lower sign Δ=Mab−r(a+b+C)≥0. Put

    p=floor(r/a), q=floor(r/b), h=r−pa, l=a−h, k=r−qb, m=b−k.

Require p+q=M−1, p,q≥max(3,C+1), h,l,k,m>0, and the virtual matrix orientation h≤l,m≤k. A physical exchange of A,B simply re-evaluates all these named integers; it is not an assumption that the old scalar K matrix is symmetric under exchange. All subsequent gates are literal after that choice.

Require the exact original graph gates:

    E=r−lp−mq=h(p+1)−mq=k(q+1)−lp, 0<E≤k;
    n=floor(mq/(p+1)), n≥1, h≥n+1;
    p+1≤m, q≤n+1, mq≥m+n;
    h0=h−n−1;
    d0=p C, e0=q C, m'=m−d0>0;
    g_max=floor(m'/(C(p+1)))≥1;
    R=ceil(h0/g_max) when h0>0, R=0 otherwise;
    l−e0≥R, k−E≥pR, l−R≥q+1, p≤k,
    (l−R)p≥(l−R)+k−1.

Let h_gap=m'−g_max C(p+1). If R≥1 require exactly

    (R−1) h_gap ≤ p q C².

If R=0 no HH-only packing holes occur and use the strip proof directly. Also require the usual nonempty complementary rank condition of the rectangle/partial-row argument, which follows from these literal dimensions, the orientation and the exact hole inequality as in the original source (when the complement already has enough rows it yields full hk rank; otherwise add its single partial row, since the inequality ensures total enough). No bound R≤2C+1 is required here.

Then actual full Segre tangent rank at r is at least

    r(a+b+C) − [ C E_mix + p q C² ],

where E_mix=E−h0(p+1) satisfies 1≤E_mix≤p+1 under the graph construction. Thus the true lower rank defect is bounded by

    C(p+1)+p q C²,

a fixed-W constant independent of a,b for every admitted literal format.

## Verification that there is no hidden ordering dependence

1. In the actual graph construction, the HL row allocation uses integer divmod mq/(p+1), the connected sector conditions use the literal degree caps and edge/vertex counts, and the HH one-owner-per-high-col property uses E≤k. The reserved low-row neighbors use k−E≥pR and the residual LH connectedness inequality verbatim. No numerical comparison p vs q or a vs b occurs in those steps.
2. The true ineffective nodal transverse LH detector requires q≥C+1 and the HL detector p≥C+1. Their exact polynomial maps and true rank-open choices are symmetric in physical axes and use no ordering. The strip dimensions pC,qC, disjoint reserved sets and q·d0 omitted HL owner count remain exactly as originally.
3. An HH-only owner uses an actual ineffective X polynomial degree p and V polynomial degree q, fixing one row and varying allocated low-col labels to obtain true transverse rank min(C,q−1)=C. The condition q≥C+1 is already retained. The one-HH-per-col graph and g_max packing ensure disjoint detector slots. Neither local divisor proof nor packing assignment compares p,q.
4. The simultaneous scale elimination relies on reserved low rows with no HH-containing high-col neighbors and HH-only rows having no HL owners, not on axis size order. The product-Cauchy rank theorem applies to the orientation h≤l,m≤k, and arbitrary subset rectangles/one partial added row via the exact permutation argument originally given; its proof uses no p,q at all. The exact holes inequality gives the necessary complementary size.
5. The ONLY discarded argument is the optional sufficient estimate using p≥q and a≤b to bound E/m, then R≤2C+1, then holes≤pq C². In this relaxed version the actual gates E≤k, R and holes are supplied/checked directly. No automatic success for every opposite-approach dyadic ratio, arbitrary lattice or disconnected graph is asserted.

The relaxed version therefore follows by the same actual physical witness proof under these literal conditions. Any use of bounded defect to obtain an independent lower family by deleting whole owner blocks is valid: if the current collection of genuine owner tangent-column blocks has nonzero linear kernel, choose any owner block with nonzero coefficient in a kernel vector. Deleting that block restricts to a proper subspace of the kernel (kernel vectors with this entire block's coefficients zero), decreasing its dimension by at least one. Repeat at most the initial defect number of times. Below the resulting rank, further deletion preserves independence. This proves bona fide ordinary lower independent marks within the same fixed additive rank loss; no computation is needed. It does not infer the upper critical rank.