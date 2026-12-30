# Minimal independent C=c=p0+1: actual quotient scalar repair

30 December 2026 JST. PAPER theorem removes the last extra C unit from `AOP-2-ArbitraryOrder-PhysicalReserve-ReserveOnlyFinalEvaluation-AllIncreases.md`. Combined conclusion: given a true lower physical (a0,k,c) threefactor mixed all-q at p0>k fractional, c≥p0+1, arbitrary extra P,H with A_base≥0, ANY increase u≥1 in the first physical A dimension has true arbitrary-order mixed all-q at r=Pp0. No f gate, P gate, or width dependence on u. Lower local gates remain mandatory.

Only missing case of the prior reserve-only proof is c=p0+1 in the extreme f=0 or f=u with t0,t>0. Interior and divisible cases already use c≥p0+1. We keep all actual construction and exact baseline formulas, and realize the same required two C quotient projections without requiring p0+2 independent vectors.

## Actual common C coordinates and nonzero group scalars

Choose common true base tuple and common x′,z as in the prior theorem. In each word p0 own C vectors z_j plus z are independent, now a full basis of C. Choose ONE common ζ generically. Express in each word's basis uniquely

    ζ=λ_0 z+Σ_j λ_j z_j.

Choose ζ outside the finite set of hyperplanes where any λ_j=0 (including λ_0), or λ_0=1, in any word. These are proper affine/linear hyperplanes for each fixed actual basis, so such a common ζ exists. This choice occurs AFTER the weighted output-rank and base opens have been intersected.

When prescribing a private quotient F:C→C^m (m=h or h+1), we may set each original fixed owner C vector's image to a NONZERO scalar multiple s_j of its assigned coordinate/graph direction. This does not change any genuine simple B,C owner constraint or normal rank because multiplying the entire evaluation row by nonzero scalar preserves its annihilator. Thus the weighted coefficients w_j=λ_j s_j in the image of ζ can be chosen independently nonzero. A group of size ≥1 can have any prescribed nonzero sum with all terms nonzero over C; a group of size k≥2 can have sum zero with all terms nonzero. These facts follow by choosing all but one generically and the last to achieve sum. All zero sums below occur only in full k-owner groups.

## f=0: exact special and ordinary actual quotient projections

Use prior reserve-only f0: t=t0+ue<k, J⊂S size t0 actual pivot, partition S\J into E_i size e. Special axis F:C→C^{h+1}, with first h−1 full B groups killing their columns and κ first-basis owners complementary E_1 prescribing two-column graph directions e_(h+1)−D_b e_h, where D=1 on J,0 elsewhere. Set F(z)=e_h.

Scale owner projection vectors by nonzero s_j as follows:
* in each first h−1 full k-owner group set weighted sum zero;
* in the last κ group split by D=1 (J) vs D=0 (remaining complementary indices). Both parts nonempty: t0>0 and t0+e<k ⇒ t0<κ. Set weighted sums respectively λ_0 and 1−λ_0, both nonzero.

Then by the exact ζ expansion its projected earlier coordinates vanish, last two coordinates are

    λ_0 e_h +λ_0(e_(h+1)−e_h)+(1−λ_0)e_(h+1)
      =e_(h+1).

Thus F(ζ) is EXACTLY the required second eval, despite linear dependence in original C. F is onto (all earlier groups, F(z),F(ζ)), true kernel c−h−1 fibers, own constraints unchanged. Original actual one mixed fiber at x′+e_1,z gives M0=−base. Final reserve-only sum axes,ζ outputs −D base + reserve coordinate planes, exact injective S as prior.

For any other ordinary reserve axis F:C→C^h, set F(z)=0 (no need this axis at mixed eval z), weighted sums zero in each first h−1 full group, sum 1 in last κ group. Hence F(ζ)=last basis exactly, onto. Again true owner constraints unchanged.

## f=u: exact graph quotient projection

Use prior reserve-only fu: t=t0−uκ>0, S and disjoint K_i in true base pivot J. On special axis F:C→C^h:
* first k actual B basis graph owners designated e_h−D_b e_(h−1), with D=1 on S∪K_1,0 elsewhere;
* κ actual extra owners designated e_h (their true M1 annihilation);
* h−2 full k-owner groups earlier columns.
Set F(z)=e_(h−1).

Scale by nonzero weighted group sums: earlier full groups zero; within the first-k graph list those with D=1 (support S∪K_1) weighted sum λ_0; every remaining first-k plus κ extra graph owners weighted sum 1−λ_0. Both groups nonempty since 0<t+κ≤t0<k and κ extra owners exist. Then exactly

    F(ζ)=λ_0 e_(h−1)+λ_0(e_h−e_(h−1))+(1−λ_0)e_h=e_h.

All projected owner constraints unchanged; onto and same private kernel fiber count. Ordinary axes i≥2 require only F(z)=last, no condition at ζ because final A=e_special only; choose arbitrary nonzero group projection scales. Actual u mixed labels at x′+e_i,z solve M0/others as −base, independent κ constraints each as prior. Final physical reserve-only e_special,ζ yields exact E_out graph supported S∪K_1 annihilated by κ actual extra owners. No base evaluation at ζ.

Thus both previous reserve-only actual output rank opens, weighted extra-word rank and exact baseline/extra count proofs apply with NO change. All q expected.

## Scope

This is a scaling of genuine quotient prescriptions on a fixed actual C basis, not changing owner C labels or assuming separate physical eval vectors independent beyond dimension. It removes c≥p0+2 to c≥p0+1 in the complete all-u local theorem. No inference for c≤p0 from this note. No Lean/H3 changes.