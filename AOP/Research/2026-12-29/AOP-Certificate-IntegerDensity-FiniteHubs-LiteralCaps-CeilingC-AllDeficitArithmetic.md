# Hub transport arithmetic clarifications and all ceiling-C upper with both maxima≥2

These are exact arithmetic/flow consequences of the preceding finite high hub graph and independently accepted mixed-kernel capacity theorem. No new physical detector lemma. The hub rank proof still subject to its indicated audit; this note does not assert floor-sum C−1 or upper ceiling C+1.

## 1. Balanced lower caps are automatic for literal affine critical

In the literal lower degree-sum M−2 phase l,m positive bounded, P+Q=M,P,Q≥C+1, exact Δ=b l+a m−r C≥0 and Δ<a+b+C. Along any fixed-compatible affine progression its leading coefficient gives
    0≤P l+Q m−C P Q≤M.
(This follows divide by the growing common scale, a/Q and b/P differ bounded.) If l>Q C, since l integer≥QC+1 and m≥1, the middle quantity ≥P+Q=M. Equality forced: l=QC+1,m=1. But Pa−Qb=l−m=QC then Pa=Q(b+C), giving exact R*=Mab/(a+b+C)=Qb. Our rank r=Qb−m=Qb−1 is NOT literal lower floor, contradiction. Thus l≤QC; mirror m≤PC. The balanced per-color ceilings are ≤C≤P−1,Q−1, exactly hub theorem scalar caps. Hence for LOWER floor(l/Q)+floor(m/P)≥C, balanced counts automatically meet caps, no additional integer cap gate. At upper with ceil sum≤C each cap immediately ≤C. This excludes only impossible endpoint equality, not valid residual floor-sum C−1.

## 2. Upper ceiling sum C, both maxima L,U≥2: ALL deficit regimes repairable

Write L=ceil(l/Q), U=ceil(m/P). If ceiling sum≤C and actual literal upper at large comparable widths, necessarily L+U=C (since l/Q+m/P≥C−(1/P+1/Q)>C−1). Choose balanced low counts l_i∈{L,L−1},m_j∈{U,U−1}; deficits D_l=QL−l,D_m=PU−m nonnegative. Their leading weighted deficit P D_l+Q D_m≤M. Thus every nonzero deficit color has deficiency1 (for this balanced choice). Hubs allow ANY missing assignments L_ij,M_ij with prescribed low counts, so choose below to optimize exact finite repair flow.

If D_l,D_m≥1, both maxima≥2 implies all mixed-source capacities≥1 by previous capacity formula. Assign missing row channels in each lowcol to distinct incident HL sources, missing col channels in each lowrow to distinct LH sources. Demands ≤C≤Q−1,P−1. Automatic repair, no extra missing-color assumption.

If D_l=D_m=0 then l=QL,m=PU. Exact Pa−Qb=QL−PU implies a=Q s−U,b=P s−L for real rational s along progression, and r=PQ s−PU−QL. Direct Δ=L U M>0 constant (L,U≥1), so this rank is literal lower for large s, not upper. Thus impossible in actual upper scope (no perfect here).

Suppose D_m=0,D_l>0, so all col low counts U, every ordinary row color l_i=L or L−1. Previous exact mixed source capacities:
- In each lowrow its LH sources have at least b=min(L−1,D_l)≥1 capacity (independent of neighbor col because all m_j=U).
- In a lowcol a neighboring deficient row color d_i≥1 has HL capacity d_i+U−1≥U (direct+borrow).
If U≥L, choose each lowcol to miss a NONdeficient row color if any; then its Q−1 neighbors include a deficient row color. If all row colors deficient, choose arbitrary missing color and another deficient neighbor exists. Its missing row channels count l_i≤L; choose the mixed HL source at one deficient neighbor with capacity≥U≥L and allocate one repair to each of those distinct target lowrows. This respects source-target cap1 and mixed source unique lowcol. For each lowrow choose any missing col color, missing col channels count U; choose U distinct LH sources of that row, each capacity≥1 (U≤C≤P−1). Both holes at same LL target then assigned opposite types; valid finite flow. All missing dims repaired.

If U<L, choose lowcols' missing row colors balanced: each row color receives at most ceil(m/Q)=ceil(PU/Q) such lowcols. At each actual lowrow u, missing row channels therefore at most ceil(PU/Q); its missing col channels count U (any missed col color). Total missing dims in its OWN row ≤ceil(PU/Q)+U≤P−1. Proof of inequality: if P≤Q then ≤2U≤C≤P−1; if P>Q then Q≥C+1≥2U+2, so P(Q−U)≥Q(U+2)>Q(U+1), implying PU/Q≤P−U−1. Hence assign every missing dimension to a DISTINCT LH mixed source in that same lowrow (P−1 available, each capacity≥1); both holes of one target get distinct sources. This uses opposite nominal type repair allowed by actual finite flow theorem, no loss from an existing col channel of same source (its active coord zero on enlarged kernel). Thus repair feasible.

D_l=0,D_m>0 symmetric. Consequently all literal upper CEILING sum C with L,U≥2 are covered by finite hubs+actual flow, regardless affine residue/missing matrix color imbalance. No enumeration.

## 3. Maximum-one side: many cases immediate, one-deficit narrow edge remains

If C≥3 and L=1,U=C−1≥2:
- D_l,D_m≥1: choose all lowcols miss a zero-low row color (D_l≥1), giving no row-channel holes. Every mixed HL source capacity≥1, assign remaining col holes in each lowcol to distinct sources (at most l=Q−D_l≤Q−1 even if all lowrows miss same col color). If a zero-low col color choose that for all lowrows for no holes; either works.
- D_l=0,D_m≥1: HL capacity min(U−1,D_m)≥1 at every row color. Each lowcol has exactly one missing row channel. Spread lowrows' missing col colors balanced (≤ceil(Q/P) incoming lowrows per color), so at most ceil(Q/P)+1≤Q−1 total missing dims in each lowcol (P,Q≥C+1≥4). Assign distinct HL sources in that col, true flow. 
- D_l≥1,D_m=0: genuine narrow remaining (all col colors U low, some row colors zero; ordinary row-color HL capacities vanish, LH capacities zero). If choose all lowcols miss a zero row color, no row holes and per-col available mixed capacity (D_l−1)U; if instead choose missing nonzero row, one row-hole but capacity D_l U. Balanced col-hole placement proves some more instances when respectively capacities ≥ceil(l/P) or ≥ceil(l/P)+1, but not all. No blanket claim here.
Symmetric for U=1. If C=2, L=U=1: both deficits positive give both zero-low color choices no holes. One-deficit-zero with other≥2 sometimes direct capacities; singleton deficit is genuine separate small edge. Not generalized here.

The residual high-degree affine issues after this are lower floor-sum C−1 and upper ceiling sum C+1 (scalar-overlap color profile), plus the narrow one-max-one one-deficit-zero capacity failure above. No general arbitrary offsets or low P/Q assertion. 
