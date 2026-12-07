# Arbitrary core size and independent scalar quotas

2026-12-07 JST. Mathematical continuation and independent audit of the actual geometric transfer. Target: the original assigned square parent `Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R2.H1.R1.H2`. The whole parent remains open. No claim of novelty relative to the literature. No Lean/kernel verification is claimed.

Dependencies: the actual strip transfer in `assigned-dynamic-quota-sharing/PROOF.md` (blob `6d6179f538780ab6c632eba8535b19e8426d9bb6`), its generic-mark extension in `generic-overmarked-core/PROOF.md` (blob `986f6f6f2534864c1a05ddc57bbb00d1d7f8047f`), and the exact local core theorem in `multiple-owner-core/PROOF.md` (blob `dbe7e775d24f0f69eb5ba8d54841023d9f6cf643`). The relevant geometric steps were independently reconstructed in the accompanying `INDEPENDENT_GEOMETRIC_AUDIT.md`. No generic-corank divisibility theorem is needed for the family proved below.

## 1. General theorem without k<s

Let a=2s, d=s-1, m>=2s, and r=ceil(s*m^2/(m+d)). Choose any integer h with 1<=h<=d. Put

    W=m-h,  k=r-sW,  e=d-h,
    Q=h^2-k,  A=Q-eW.

Assume 1<=k<=h^2 and A>0. In particular Q>0 and h>=2. There is no assumption k<s, nor any assumption that h=m-floor(r/s).

Choose nonnegative integers q2,q3, not both zero, and a filler width F such that

    W=4q2+6q3+F,
    F=0 or F>=2.

Let

    L=min(h,k,floor((d-2e)/2))>=1,
    U=Q-eF>0.

For each pair i=1,...,s choose an integer core-owner count z_i>=0 with sum_i z_i<=k. For each scalar angle j=0,1 independently, choose nonnegative integer quotas x_ij,y_ij satisfying

    x_ij<=q2 L,   sum_i x_ij<=q2 k,
    y_ij<=q3 L,   sum_i y_ij<=q3 k.

When one of q2,q3 is zero, its quotas must be zero. Define

    R_ij=[A-4x_ij-6y_ij]_+,

    M_i=0                                      if z_i=0,
        min(U,2h-2)                            if z_i=1,
        min(2U,2z_i(h-1))                       if z_i>=2,

    J_i=min(U,z_i(2h-z_i-1))                    if z_i<=h,
        U                                      if z_i>=h.

The generic complex conormal dimension delta at r actual rank-one triples satisfies

    delta <= sum_i max(0,
                       R_i0+R_i1-M_i,
                       R_i0-J_i,
                       R_i1-J_i).                         (GUC)

Consequently the right side being zero proves full tangent span, expected generic rank, and the exact bounded integer witness of the assigned problem.

### Proof: actual points and local reduction

Use sW pure points in s first-factor pairs, with common h-dimensional long-factor cores, and k mixed points with generic core products y_l tensor z_l. The pure count plus mixed count is exactly r. The generic marked products have independent evaluations because k<=h^2. Every subset of at most h of either factor list can simultaneously be independent, as all such full-spark and product-evaluation conditions are nonempty polynomial opens on the same irreducible factor parameter space.

The pure-strip square and its repeated-derangement witness depend on d,h and the block width, not on k<s. For a block owned by l mixed labels, the projected interpolation spaces only require the retained l marked factor directions to be independent. This holds when l<=h, independently of the total k. The scalar capacity is c=2e+2l because l<=L ensures c<=d.

There are q2 blocks of width two at angle 0 and q2 at angle 1, and q3 blocks of width three at each angle. The filler is inactive and contributes eF common rank-one evaluations per scalar. Thus the common quotient dimension is U=Q-eF. The angle-j active blocks contribute

    C_ij=e(W-F)+4x_ij+6y_ij

scalar-only rank-one evaluations. Their residual dimension is

    [U-C_ij]_+=[A-4x_ij-6y_ij]_+=R_ij.

### Proof: packing and independent ownership

For a fixed angle, concatenate x_ij tokens in pair order on q2 cyclic slots. The number of tokens of one pair at a slot is at most ceil(x_ij/q2)<=L. Total occupancy at any slot is at most ceil(sum_i x_ij/q2)<=k. This realizes the width-two ownership counts. Use the same construction separately for y_ij on the q3 slots. Repeat independently for the other angle.

The actual dynamic-pole construction realizes every block's ownership count vector independently, and also the independent core-owner vector (z_i). Its affine lower-envelope proof uses only that at most k labels are requested, not that k<s. It applies unchanged when all s pairs own core labels or when a pair owns several labels. Unused labels may be discarded.

Specifically, if b_i^core gives the core counts and b_ib gives a block's counts, choose

    p_il=C+b_i^core-2il>=0,
    q_ib=D_b+b_i^core-b_ib>max_l p_il.

Actual mixed amplitudes epsilon^p_il and actual pure slopes theta_ib+epsilon^q_ib kappa_it have leading head exponents

    p_il-q_ib=C-D_b+b_ib-2il.

Each retained mixed head row isolates its block owner. Each retained mixed core row isolates its core owner. The radial constraints are unaffected by the amplitudes. Hence the limit remains block diagonal by pairs. This construction does not share one core label across different pair blocks.

### Proof: local core rank and lifting

For pair i, after k generic marked products and eF common rank-one rows, the z_i owned matrix tangents have exact two-scalar row-space dimension M_i; both scalar projections have dimension J_i. Adding independently generic scalar-only evaluation families with residual dimensions R_i0,R_i1 leaves exactly

    max(0,R_i0+R_i1-M_i,R_i0-J_i,R_i1-J_i)

dimensions, by the independently audited local multiple-owner theorem. That theorem allows all 0<=z_i<=k<=h^2; z_i>=h simply saturates both scalar components.

In the actual repeated-derangement specialization for one pair, external tail differences vary independently. The scalar-evaluation rank witnesses, projected-basis minors, and strip determinants are nonempty open conditions on those actual variables. The final matrix is separated by pairs, so each pair's nonzero rank minor and all basis minors coexist on the common irreducible actual factor space. The nonzero minor lifts first through the local support scalings and then through the one actual epsilon parameter. Thus it is a minor of the tangent map at genuine rank-one triples and proves (GUC).

No part of this argument uses k<s. That inequality was needed only for the earlier arithmetic shortcut that guaranteed an unowned pair and used its zero-owner quota as a compulsory lower bound.

### Integer-budget consequence

For a balanced single width B, an exact zero-cap menu with k>=s must account for the number s of pairs. Set

    Treq(z)=ceil([2A-M(z)]_+/(4B)).

Choose s values z>=0 with total <=k, discard any option with Treq(z)>qL, and minimize the sum of Treq. The menu succeeds exactly when this minimum is <=qk. A finite dynamic program can keep both number of assigned pairs and number of used labels. For the minimization, z>h gives no additional rank and may be omitted. The older unbounded-parts shortcut based on an automatically unowned pair must not be used for k>=s.

## 2. The entire previously restricted perfect family

For every integer t>=4, define

    s=4t^2,  a=8t^2,
    m=(2t-1)(6t-5)=12t^2-16t+5,
    r=t^2(6t-5)^2.

Then the actual complex tangent span at r triples is full. Consequently

    grank_C(8t^2,m,m)=t^2(6t-5)^2

and the exact assigned bounded integer witness exists for every t>=4, including 5 dividing t. This extends the earlier construction's restriction 5 not dividing t; it is not a novelty claim about these ranks in the literature.

### Expected rank and enlarged core

One has m+d=4(2t-1)^2 and therefore r(m+d)=sm^2. Also m-a=4(t-2)^2-11>=5. Choose the enlarged core

    h=3t^2-t+1,
    k=9t^2,
    W=9t^2-15t+4,
    e=t^2+t-2,
    A=27t^2-36t+9,
    H=h-1=3t^2-t,
    L=t^2-t+1.

These are exactly the definitions in Section 1: r=sW+k, e=d-h, and A=h^2-k-eW. The former minimal core was h-2; increasing it twice adds 2s to k and 2(m-1) to A. Here k>=s, which explains why the earlier restricted menu did not cover this construction.

All required inequalities hold. In particular W>=88, h<=d, k<=h^2, and

    Q-6H=t^2(9t^2-6t-20)+4t+1>0.

Thus Q is larger than every local core dimension needed below. The cap in L is inactive except for floor((d-2e)/2), whose value is the displayed L. In particular L>=13. The integer H is always even. A is even for odd t and odd for even t.

### Core owners and residual targets

Give z_i=2 labels to 3t^2 pairs and z_i=3 labels to t^2 pairs. Then there are exactly s pairs and exactly k labels:

    3t^2+t^2=s,
    2(3t^2)+3(t^2)=k.

Because Q>6H, their local dimensions are

    M_i=2z_i H,
    J_i=z_i(2H+1-z_i).

For odd t, prescribe R_i0=R_i1=z_i H.

For even t, split each z-class into two equal halves, possible because both class sizes are even. Give these halves sigma_i=+1 and -1. Prescribe

    R_i0=z_i H+sigma_i,
    R_i1=z_i H-sigma_i.

For either parity of t, the residual sums equal M_i and each residual is at most J_i. Indeed H>=44 and z_i is 2 or 3, so J_i>=z_iH+1. All residuals are positive and below Q. Each angle has

    sum_i R_ij=kH,

because the sigma values sum to zero. Hence the exact local core criterion will annihilate every remaining scalar if these residuals can be supplied by actual head quotas.

### Integer demands

For each angle j define

    D_ij=(A-R_ij)/2.

These are positive integers. For odd t, both A and z_iH are even. For even t, both A and the shifted residuals are odd. Uniformly,

    D_ij >= (18t^2-33t+8)/2 >=82,
    D_ij <= (21t^2-34t+10)/2.

The perfect identity sA=k(m-1)=k(W+H) gives, for each angle separately,

    sum_i D_ij=kW/2.

We will solve 2x_ij+3y_ij=D_ij with the required capacities, independently for the two angles.

### Width-two and width-three block counts

W is even. Choose

    q3=1 if W is 2 modulo 4,
    q3=2 if W is 0 modulo 4,
    q2=(W-6q3)/4.

Then W=4q2+6q3, so F=0. Moreover

    q2 >= (9t^2-15t-8)/4 >=t^2.

The last inequality holds for t>=4 because 5t^2-15t-8 is positive there and increasing.

### Explicit parity-compatible quotas at each angle

Fix one angle and write Nodd for the number of its odd demands D_i.

If q3=1, let y_i be either 2 or 4 when D_i is even, and either 1 or 3 when D_i is odd. The possible total sums are every integer of the required parity between

    2s-Nodd and 4s-Nodd.

The target q3k=9t^2 lies in that interval for every 0<=Nodd<=s=4t^2: its lower endpoint is at most 8t^2 and its upper endpoint at least 12t^2.

If q3=2, let y_i be either 4 or 6 for even D_i, and either 3 or 5 for odd D_i. The possible total sums are every integer of the required parity between

    4s-Nodd and 6s-Nodd.

The target q3k=18t^2 lies in that interval: the lower endpoint is at most 16t^2 and the upper endpoint at least 20t^2.

In both cases the target has the necessary parity. Indeed

    sum_i D_i=kW/2,
    W/2-q3=2q2+2q3,

so sum_i D_i and q3k have the same parity. Every y_i has parity D_i. To make the construction fully explicit, start with each lower choice and increase exactly

    (q3k - sum_i lower_i)/2

of the pairs to its upper choice. This is an integer between 0 and s, proving existence without any additional matching assumption.

Set x_i=(D_i-3y_i)/2. It is integral and nonnegative, because D_i>=82 and y_i<=6. It satisfies the per-pair capacities:

    y_i<=6<=q3L,
    x_i<=D_i/2 < (21/4)t^2 < 13t^2 <=q2L.

The total quotas are exact:

    sum_i y_i=q3k,
    sum_i x_i=(kW/2-3q3k)/2=q2k.

Perform this construction independently for each scalar angle. Section 1's cyclic packing and dynamic lower-envelope ownership then realize all these counts with genuine actual factors.

### Conclusion

The quotas give

    A-4x_ij-6y_ij=A-2D_ij=R_ij.

For every pair, R_i0+R_i1=M_i and R_ij<=J_i. Every summand in (GUC) is zero. Thus the actual generic conormal is zero, with no divisibility rounding and no restriction on 5 dividing t.

The construction uses exactly the expected number r of points. A nonzero maximal minor of the original Jacobian has degree at most 2am^2 in all factor variables. The grid {0,...,2am^2} in each coordinate cannot annihilate a nonzero polynomial of that degree, by induction on variables and the univariate root bound. Hence there are factors in the exact bounded integer grid of the assigned statement with surjective tangent map. The usual dimension lower bound then gives the stated equality of generic rank.

## 3. Limits

This is a general sufficient theorem for arbitrary core size and independent scalar quotas, plus a uniform application. It does not establish that suitable integer quotas and core sizes exist for every admissible square format, does not address all odd first axes, and does not solve the assigned parent. Its multiple-owner rule means several labels assigned to one pair; it still assigns each label's core rows to only one pair. No unsupported transversality of coupled different-pair cores is used.

The proofs here are mathematical arguments built on the separately audited geometric transfer. They require formalization and original-checker integration before any Lean or official acceptance claim.
