# Cyclic Fourier one-sided arms at arbitrary rational density

2026-12-08; target Arxiv.0805.3777.isGenericRank_of_le_critical. Paper proof (M), exact computations (C), arithmetic Lean candidate (P), original and assigned parent open (O). Baseline main 6a3eaf9318de6e4ed393089d688725935e352772, ledger 9a1bac33e5e9335d8a04e8ca39e0a4329616e607. Previous reciprocal-rational-grid PROOF.md blob b2a53539ebdbe63c303f06104c6bebedd1493a30. Earlier Fourier jet/mask work is credited; this is a different two-arm residual problem.

## Exact rank without divisibility

Let E,B,C have dimensions n,p,q with 1<=u<=n<=p and q>=1. Take (n-u)p actual rank-one pairs x,y in E x B giving x tensor y tensor C arms, and s pairs y,z in B x C giving E tensor y tensor z arms. Their generic span has dimension (n-u)pq + min(upq,ns).

The number of generators and ambient dimension give the upper bound. By monotonicity it suffices to take 0<=s<=pq. Choose a primitive pth root omega, B basis b_j (0<=j<p), and n-by-u W with every <=u rows independent, e.g. W[e,k]=(e+1)^k. Set W_j=diag(omega^(ej))W for 0<=e<n. For each j take n-u basis vectors of the annihilator of im W_j in E paired with b_j. The residual annihilator has upq coordinates f_j in C^u tensor C*, its jth component W_j f_j. Fourier transform g_l=sum_j omega^(lj) f_j is invertible. A radial probe y=sum_j omega^(lj)b_j with z_i gives scalar equations W[e,:]g_(l+e)(z_i)=0. A fixed mode h receives at most one equation from each probe because n<=p.

Choose m_l=floor((l+1)s/p)-floor(ls/p) probes of mode l, extended periodically. Sum m_l=s and each m_l<=q. The load N_h=sum_(e=0)^(n-1)m_(h-e) telescopes to floor((h+1)s/p)-floor((h-n+1)s/p), so N_h=floor(ns/p) or ceil(ns/p), including wraparound; sum N_h=ns.

In mode h choose T=min(N_h,uq) equations grouped by e. Each group has <=q distinct probes. Assign the groups consecutively to cyclic slots 0,...,q-1; within a group slots are distinct and each slot receives <=ceil(T/q)<=u distinct e. For this mode specialize selected z_i to their assigned C-basis vectors. The W rows in each slot are independent, hence rank T. Each mode has a nonzero minor polynomial in the SAME actual z_i variables, since a probe occurs at most once per mode. Product of all these minors is nonzero over C; intersect also the nonzero-factor opens. Thus all modes simultaneously attain rank T. All N_h are on the same side of the integer uq (allowing equality), so sum_h min(N_h,uq)=min(ns,upq). Add (n-u)pq. This includes s=0,u=n,p=n and n not dividing up. In particular s=ceil(upq/n) suffices.

## Rational slope finite reduction, with no long-axis divisibility

Let 1<=u<n,h=n-u,b,c>=n and a=u(b+c-2)/h a positive integer. Split each long axis into one distinguished block n+residue mod n and ordinary n-blocks. In a p-by-q cell place s(p,q)=ceil(upq/n) full points. Only the distinguished-by-distinguished cell may round; total points exactly r=ceil(ubc/n).

For each cell choose least b0<=b,c0<=c congruent to b,c modulo L=nh whose block lists include the chosen widths p,q. The representatives are <=L+2n-1: start with least representative in [n,n+L-1]; if an ordinary n-block is required but absent, this is just a distinguished block <=2n-1 and adding L suffices. Choose base blocks including this cell. a0=u(b0+c0-2)/h is integral. Split A into A0 and un-dimensional summands for batches of h additional ordinary blocks along either long axis. The base local system has s(p,q) full marks and incident row/column arms from other base blocks. A column batch supplies hup incident labels. Split its growth summand into u copies of dimension n and allocate hp row pairs per copy. The central radial arms project onto each copy with the common central long pairs. The preceding theorem fills each copy since p>=n and ns(p,q)>=upq. Row batches use the transpose.

For a fixed cell all base and growth minors are individually nonzero on the same actual supported factor space: arbitrary first factors can be specialized into the indicated summands for each cell witness and the shared central long pairs remain variables. Their product is nonzero; then take the product of full local cell minors in the common global factor ring. Varying the long-factor directions in a supported tangent permits each projected arm to lie individually in the target cell, so the span is the direct sum of the local spans. Dominance gives generic rank r. This is a uniform finite reduction for each fixed u,n, conditional on the base cell systems. Not a finite reduction across unbounded n.

## Density 2/5

For u=2,n=5,h=3 enumerate minimal reps for every (residue mod15,cell width) from 5..24, restrict b0<=c0 by transpose and 3|(b0+c0-2). There are 129 base cell systems. Compute a0=2(b0+c0-2)/3, central count s(p,q), row/column arm counts by summing over other base blocks. All 129 passed the primary finite-field checks (7 GF2 and 122 GF1009). An independent rebuild and purely integer C++ GF1009 elimination verified all 129. Nonzero integer minors mod prime lift to C. Hence for every b,c>=5 with 3|(b+c-2), grank_C(2(b+c-2)/3,b,c)=ceil(2bc/5), without 5|b,c. See compact independent verifier. No priority or new coverage of assigned square parent asserted; the displayed first dimension need not be the smallest.

## Limitations / counterexample

If p<n the same probe can occur repeatedly in a mode; the formula is false in general. At n=3,p=2,q=2,u=2,s=3 radial arms have dimension9 generically and quotient dimension pq-s=1; two row pairs add at most two dimensions, not three. Rank11 is attained by S spanned by three independent rank-one matrices and having nondegenerate annihilator, with two independent first factors. Thus rank11, not12. More generally generic rank <=ns+(n-u)p min(q,pq-s) when s<=pq. This is not a tensor conjecture counterexample.

For ordered original formats the reduced slope denominator n=(a+b+c-2)/gcd(a,b+c-2) can exceed b,c (e.g. 9,10,10 gives 27). Hence the condition b,c>=n remains substantial, and base nonvanishing for unbounded n remains unproved. Next: small-middle-dimension coupling respecting the quotient bound and uniform base proofs. Exact original target excludes (3,odd,odd square). No geometric Lean proof, no official submission, no archive-wide reproof or novelty claim.

Sources: Friedland arXiv:0805.3777; Abo-Ottaviani-Peterson arXiv:math/0607191; Formal Conjectures TensorRank isGenericRank_of_le_critical; retained reciprocal-rational-grid proof above.
