# One-owner width-two mixed critical ranks, both one-unit signs (C≥2)

This extends the independently accepted width-two perfect mixed theorem by exact one-unit lower/upper excess. It is a statement about actual mixed states, not the pure parent critical rank.

Let W be a physical Segre core of ambient dimension M, sum of projective dimensions w, and C=w−1≥2. Let n=2, m≥1 be the other dimensions. One genuine own full point is used, with inclusive B/A derivative counts P,Q and external counts P−1,Q−1. Assume
   Pm+2Q+C=2M m+ε,  ε∈{−1,0,1},
   1≤P/2≤M−1, 1≤Q/m≤M−1,
   H_B=2(M−1)−P≥C, H_A=m(M−1)−Q≥C.
Then the actual mixed rank equals min(2M m,2M m+ε). Lower sign means all expected columns independent, upper means full rank. The transpose is valid. The ε=0 theorem was already proved; the proof below covers both new signs and states all integer gates.

## 1. True active star and one-axis case

When m=1, transpose to the one-axis terminal. Choose the inclusive radial pure W vectors independent with the owner tangent intersecting their span in exactly its radial line (the H gate), then fill the remaining quotient by generic simple external vectors up to its dimension. The argument of the perfect terminal works verbatim for either sign with min rank.

For m≥2 choose actual owner coordinate e0 and its tangent star S of dimension M0=C+2, with V the C+1 neighbor directions. The dense pure star chart is as before. Fill u outside words each by two B-fibers, v outside words each by m A-fibers, with u+v=M−M0. Need u≤floor((H_A−C)/m), v≤floor((H_B−C)/2). These capacities are nonnegative by hypothesis. Explicitly
   (H_A−C)/m=P/2−1−(C+ε)/(2m),
   (H_B−C)/2=M−1−(P+C)/2.
Their floor sum is at least M−M0 exactly when
   (C+ε)/m ≤ C−ζ,  ζ = (P+C mod 2) in {0,1}.
This follows by moving the integer lower bound on the first floor and expressing ceil((P+C)/2) as (P+C+ζ)/2. For C≥3,m≥2 even the worst ε=1,ζ=1 obeys (C+1)/2≤C−1. For C=2, m≥3 obeys the analogous bound, and m=2 with ε=1 is impossible by parity of Pm+2Q+C. Thus the allocation exists in all stated cases. It leaves active P'=P−2u, Q'=Q−m v, same ε, same H gates relative to M0. Moreover P'≥2+(C+ε)/m>2, Q'≥m+C(m−1)/2+ε/2>m, so density lower gates hold, upper via H. Outside ranks are independent coordinate blocks disjoint from owner tangent. As earlier, it suffices to prove a rank witness on active single-vector W of dimension M0 and then intersect its nonzero minor open with the actual dense pure chart for external W labels.

## 2. Peel the active width with the exact sign retained

In the active state write P for P'. The H_B gate implies P≤M0, while P≥3. Put
   r=M0−P∈[0,C−1], t=P−2=C−r≥1, d=C+1,
   D=d+r+1=M0+r, x=P−1=d−r.
The H_A gate is exactly t m≥C+ε (because Q=((2M0−P)m−C+ε)/2). Remove zero-owner B blocks of width q=2/gcd(P,2) whenever the remaining m1=m−q≥1 obeys t m1≥C+ε. The zero-owner block is exactly perfect directional-only, using inclusive P and the allocated true A-fibers as in the earlier peeling lemma; its two densities sum M0 and are within [1,M0−1], so the independently accepted projected theorem gives actual full rank. The residual Q1 stays integral, keeps ε and its H gate, and has density at least1: for m1≥2, Q1/m1 ≥M0/2−(C+1)/4=(C+3)/4≥1, and for m1=1 its positive lower bound M0/2−(C+1)/2=1/2 plus integrality gives Q1≥1. The upper density follows from H. A-block physical labels of own, external, and zero-block fibers have the same surjective common parameter projections as in the perfect peel. The original decomposed rank is the sum of the zero block full rank and the residual expected rank, and this gives exactly the appropriate global lower or upper sign, because the zero block contributes zero excess. 

At the minimal remaining m, if m=1 use §1. Otherwise
   m < (C+ε)/t+q ≤ (C+ε)/t+2.
Let A_ext=Q−1. Exact arithmetic gives
   2 A_ext=(m−1)D+r+ε.
This controls all parity choices below.

## 3. Slot counts for r≥1

Choose e_j for the m−1 complementary B slots with
   0≤e_j≤t,   e_j≡D mod2,   ∑e_j=r+ε.
This is feasible: (m−1)t≥r+ε follows from tm≥C+ε, and parity follows from the above equality. D and t have the same parity. If D even, allocate steps2 from zero. If D odd, need additionally m−1≤r+ε. The minimal-width bound proves this:
- ε=−1: (C−1)/(C−r)≤r, because (r−1)(C−r−1)≥0 for 1≤r≤C−1.
- ε=0: C/(C−r)≤r+1.
- ε=1: (C+1)/(C−r)≤r+2, because (r+1)(C−r−1)≥0.
Hence m−1<r+ε+2, and m−1≡r+ε mod2 when D odd, giving the needed inequality. Allocate first one per slot for odd parity, then increments2.

Put a_j=(D+e_j)/2, s_j=d−a_j≥0. Then ∑a_j=A_ext, a_j=r+1+e_j+s_j, and x=1+e_j+2s_j. Allocate the e_j duplicate-direction occurrences among the r first-strip basis directions: for ε=−1, use r−1 distinct directions; for ε=0, all r once; for ε=1, all r plus one repeated occurrence (inside the same slot if necessary). This is possible because r≥1 and the total is exactly r+ε.

## 4. Actual slot witness, either sign

Choose owner e0 a0 b0, V=U⊕R dimensions x,r, and external B labels u⊗(a1+λ_u a0) for a basis u of U with distinct diagonal λ values. Their columns at b0 fill first U; their columns at each b_j identify last U with −ΛU in second. Remaining first strip R is shared globally and every slot has second V, last (C e0⊕R). All these B columns are independent.

For slot j, partition U into u0, e_j single coordinates (one per allocated first-direction occurrence, even if one R direction is repeated), and s_j pairs. Add a_j external A labels: every R basis v⊗b_j, each allocated duplicate (v+u_l)⊗(b_j+b0), one (e0+u0)⊗b_j, and one sum of the two U coordinates in each pair at b_j. Exactly as in the perfect width-two witness, their a0 columns span independent second subspace L_j of dimension a_j (R, all singles, and pair sums). Their a1 columns modulo L_j fill every last R and e0 coordinate, the s_j independent Λ-pair difference classes in second, and each designated first R direction. Repeating one first direction gives exactly one redundant a1 column if ε=1, not a loss of any local slot row. If ε=−1, every other residual coordinate is filled and all columns are independent, with only the unallocated first R coordinate left. Thus the actual active rank is the exact min for either sign.

## 5. The case r=0, ε odd

For r=0 and nonzero odd ε, the parity equality forces D=M0 odd and m even. Thus q=2, t=C odd≥3, and the minimal allowed width is m=2 for either sign (since 2C≥C+1). There is a single complementary B slot, no shared first R. U=V of even dimension d. The same external B graph fills first U and identifies last U with the second via distinct Λ. Residual is second V and last e0, dimension d+1 odd. For ε=−1, choose exactly d/2 A labels with W vector a disjoint-pair sum in U and B vector b1. Their a0 pair sums and a1 Λ differences span all V, independent, leaving the one last e0. For ε=1, add one more actual projected A label (e0+u0)⊗b1; its a0 column is within already-filled V and its a1 column fills last e0. This realizes the exact min. The ε=0 case remains the earlier perfect theorem.

## 6. True physical star lifting and scope

The active construction gives a nonzero expected-rank minor on independent external W vector parameters; the owner W vector can stay e0 fixed. The actual zero-owner peel implications preserve this nonempty open by the common shared-label proof. Intersect with the dense open where all active external W vectors have nonzero e0 coefficient, lift by the true pure chart into the original W factors, and quotient the already-filled outside coordinate blocks. This yields the claimed actual physical witness, not just an arbitrary projected assignment.

This proves the literal width-two mixed state with excess −1,0,1 and specified gates, not an all-ranks theorem for arbitrary P,Q, nor a general owner theorem for larger widths. A nearby pure global grid with many such one-unit cells has an aggregate excess/defect, and its pure r need not be the true critical floor or ceil; converting the remaining cell cokers to an actual global new pure-point rank needs a separate proof. No Lean or priority statement.
