# F-047-global — Hierarchical cross transfer, balanced relay routing, and a parity obstruction

2026-12-02 JST. Mathematical proofs (M), exact finite checks (C), Lean not verified (P), original Friedland conjecture open (O). The proof uses actual rank-one factors and is independent of the earlier marked-tangent existence theorems. No claim of priority relative to the literature or of newly solved formats relative to all known results.

## 1. Actual cross-evaluation transfer by a labeled binary tree

Work over C. Partition the r point labels into c groups I_g of sizes m_g. Each group is initially assigned the third coordinate vector e_g. For each nonempty group choose a rooted binary tree with its labels as leaves, and label each internal node by a destination coordinate h different from g. Give the root depth 1. Define

    z_i(eps) = e_g + sum_{v ancestor of i, i in the right child of v} eps^depth(v) e_dest(v).

For a pair i,j of distinct leaves in a common group, their lowest common ancestor v determines the leading term of z_i-z_j: it is +/- eps^depth(v) e_dest(v), with only higher powers following. The actual tangent annihilator H satisfies H(x_i,y_j,z_i)=H(x_i,y_j,z_j)=0. Thus the normalized row

    eps^(-depth(v)) H(x_i,y_j,z_i-z_j)=0

is an actual consequence over C(eps), polynomial in eps, with specialization at eps=0 equal to +/- H(x_i,y_j,e_dest(v))=0. The reversed ordered pair gives the other cross evaluation. An internal node separating u and v leaves therefore transfers 2uv ordered cross evaluations to its destination. Each unordered pair occurs at exactly one node. This uses actual differences of factor vectors, not independent fictitious pair coefficients.

If the group contains M leaves, a caterpillar tree that peels off one leaf at a time has node weights 1,2,...,M-1 in units of unordered pairs. Their subset sums include every integer in [0,M(M-1)/2], by induction adding the next weight. Consequently every split of the pair supply into two nonnegative integer amounts is realized by such a tree, including a zero amount.

For M>=5, every three-way split is also realized by some binary tree. For M=4 the only positive sorted triple not realizable by a binary tree is (2,2,2): the positive alternatives (1,1,4) and (1,2,3) are realized by balanced and caterpillar trees, respectively, and two-way splits were proved already. At M=5, the maximum of three requested amounts is at least 4. Peel off a leaf (weight 4) into a largest bin; the remaining four-leaf problem is solved as above unless the remainder is (2,2,2). In this exceptional case the original requests are (2,2,6); split the five leaves as 2+3 with root weight 6, then use weights 1,2,1 in the two subtrees to fill the other two bins. For M>=6, the maximum is at least M(M-1)/6 >= M-1. Peel off a leaf into a largest bin and invoke induction on M-1>=5. This is a construction for arbitrary M and not a finite search. More than three arbitrary destinations are not claimed.

## 2. Rigorous box certificate for arbitrary such routing

Assume m_h<=min(a,b). Write p_gh for the number of unordered pairs from source g routed to h. For each target h independently, require disjoint coordinate boxes in its quotient of size (a-m_h) by (b-m_h), one m_g by m_g box for every g with p_gh>0. This is a sufficient packing criterion. Define

    d=ab-r, s=a+b-2,
    D_h=(a-m_h)(b-m_h)-(r-m_h)=d-m_h*s+m_h*(m_h-1).

Then the generic corank of the ORIGINAL r-point Jacobian is at most

    sum_h max(0,D_h-2 sum_g p_gh).

Proof: append the normalized polynomial rows of section 1 to the actual annihilator system, preserving its rank over C(eps). At eps=0 the system separates into c independent slice systems: own-group two factor annihilations, all r scalar pair evaluations, and the transferred ordered cross evaluations. Fix one target h. Choose its own group's first and second vectors as independent coordinate vectors and work on their quotient. In each disjoint incoming box choose the source's projected first and second vectors to be the m_g distinct row and column coordinate vectors of the box, with consistent label order. Its m_g diagonal scalar evaluations and its selected 2p_gh ordered cross evaluations are distinct coordinate cells. Other labels (neither own group nor an incoming source) can be chosen to evaluate unused cells, up to the available dimension. Thus the target rank achieves at least ab-max(0,D_h-2 sum_g p_gh). Nonzero minors of this slice system are polynomials in the original common first/second variables; the choices for different targets need not coincide, because their finitely many nonzero minors have nonzero product. Specialize common rational first/second vectors at a nonzero value of this product. The augmented system at eps=0 achieves the claimed summed bound, and therefore its rank over C(eps) is at least this large. Nonzero rational eps avoiding finitely many roots yields the actual rank certificate. This argument respects common rank-one factors and every pair difference relation. It does not use independent arbitrary normal subspaces.

## 3. Balanced relay theorem with exact rounding

Let r=cm+t, 0<t<c, L=c-t, m>=2, L>=3, t>=2, and 2(m+1)<=min(a,b). Put s=a+b-2,d=ab-r and

    S=m(m-1)/2, U=m(m+1)/2,
    E=max(0,ceil((d-m*s)/2)),
    H=U-ceil(max(0,d-(m+1)*s+m(m+1))/2).

The L small groups have m points, the t large groups have m+1. The small-group signed residual is d-ms+2S; the large-group signed residual is d-(m+1)s+2U. Thus a small target receiving S+E unordered-pair units and a large target receiving at least U-H units suffice. H is the spare pair capacity per large group, after rounding its own-size target's demand upward.

Sufficient conditions: H>=0. If E>0 require H>0 and tH>=LE. When E>0 and H does not divide E, also require H-1<=S. Require the small-target box capacity floor((a-m)/(m+1))*floor((b-m)/(m+1)) to be at least

    1                     if E=0;
    1+E/H                 if E>0 and H divides E;
    3+ceil(E/H)           otherwise.

Each large target needs at most one box, guaranteed by 2(m+1)<=min(a,b). Under these conditions the actual r-term tangent spans all a*b*c dimensions. At r=ceil(abc/(a+b+c-2)) this proves the exact generic rank. The conditions are sufficient, not necessary.

Construction: if E=0 simply route all small supplies along the small cycle and all large supplies along the large cycle. Otherwise, label the small targets i=0,...,L-1. Define B_i=H floor(iE/H) for 0<=i<L, and B_L=LE (the final partial injection matters). Put h_i=B_(i+1)-B_i, b_i=iE-B_i for 0<=i<=L. Then h_i>=0, b_0=b_L=0, 0<=b_i<=H-1, and b_(i+1)-b_i=E-h_i. Use ceil(LE/H)<=t distinct large sources to supply these injections: use floor(h_i/H) sources of size H and one source of size h_i mod H if nonzero. All injections except possibly the final source have size H. Hence each small target receives at most ceil(E/H)+1 large sources, or exactly E/H when divisible. A large source sends its injection amount to its chosen small target and its remaining U-minus-injection pair units to the next large target cyclically. This leaves every large target at least U-H. Since t>=2, the large-to-large destination is never self.

Set C=max_i b_i. Each small source j sends S-w_j pair units to small target j+1 and w_j units to target j+2, with indices modulo L, where w_j=C-b_((j+2) mod L). The use of j+2 in the formula is essential. We have 0<=w_j<=S by the hypothesis, or w_j=0 in the divisible case. Since L>=3 both destinations differ from the source. Small target i receives S-w_(i-1)+w_(i-2)=S+b_(i+1)-b_i=S+E-h_i from small sources, plus h_i from large sources. Therefore it receives exactly S+E. Every source splits into at most two destinations, so section 1 realizes all supplies. Each small target has at most two small incoming sources and the claimed number of large sources; in the divisible case it has only one small incoming source. The stated disjoint box condition guarantees section 2's certificate. This completes the mathematical proof. It works for arbitrary t/L satisfying the inequalities, not only integral ratios or perfect formats.

## 4. Explicit unbounded perfect families for every rational fractional average

For every integer K>=2, 1<=j<K, and m>=4K+5, put

    A=2(mK+j),
    B=A+((2-2A) mod 2K),
    u=(A+B-2)/K,
    L0=2B-u, c=K L0, r=(mK+j)L0.

The residue is chosen in [0,2K-1]. Then u is either 4m+2 or 4m+4, hence even. Indeed the correction 4j+residue-2 is a positive multiple of 2K less than 6K. We have AB=(mK+j)(L0+u), s=Ku, and d=(mK+j)u, so r(s+c)=ABc. Also r/c=m+j/K. The small and large group counts are L=(K-j)L0 and t=jL0. The residual demands give E=ju/2 and H=(K-j)u/2 (the latter is at most U, by the lower bound on m). Therefore tH=LE exactly. The bound m>=4K+5 gives H-1<=m(m-1)/2, by u<=4m+4 and K-j<=K-1. All group-count and axis-size conditions of section 3 hold. Each factor of the small-target box count is at least 2K-2, since (A-m)-(2K-2)(m+1)=m+2j-2K+2>=0 and B>=A. Thus the capacity is >=(2K-2)^2>=K+2>=3+ceil(j/(K-j)). The ordered critical range holds: c=(2K-1)B-A+2>=B, d>=s+1, and c<=r<=AB-s-1=(A-1)(B-1). By section 3 and the dimension lower bound,

    grank_C(A,B,K L0)=(mK+j)L0.

This proves unbounded exact families for EVERY rational fractional average j/K in (0,1), not every format having that fractional average. No claim of novelty against the entire literature.

## 5. An intrinsic parity obstruction to the pure-direction certificate

For any partition with m_h<=min(a,b), the exact signed budget identity is

    sum_h D_h = abc-r(a+b+c-2)+sum_h m_h(m_h-1).

At a perfect format the sum equals the full supply of ordered cross evaluations. Any pure-direction pair routing (including arbitrary trees, not only the relay) transfers two ordered evaluations for each unordered pair and has even capacities C_h with sum_h C_h<=sum_h m_h(m_h-1). A full certificate requires C_h>=D_h for every h. Thus every negative D_h or odd D_h prevents this particular certificate, because C_h>=0 is even, so the required total exceeds the available supply. This is not an upper bound on the rank of the true perturbed Jacobian: higher-order effects or directions mixing slices can change the conclusion.

In particular all three axes even and perfect r odd imply d odd and s even in every orientation, so all D_h odd and the certificate fails in all orientations for every partition with these size bounds. There is an unbounded family: for n=6k, k>=1, set a=b=n, c=2n^2/3-2n+2, r=n^2-3(n-1). Then c even, r odd, n<=c<=(n-1)^2, r=3c/2, and r(2n+c-2)=n^2 c. Every member has the stated obstruction. This is a rigorous limitation of the certificate, not a counterexample to Friedland. The next genuinely different task is transfer using a vector supported on multiple target coordinates, such as e_h+lambda e_k, and proving the coupled residual evaluation map full rank without wasting any pair's two equations. It is NOT proved here that all such mixed transfers work.

## 6. Executed evidence and audit

Python/NumPy 2.3.5/Numba 0.65.1, exact integer arithmetic. `python screen.py` and `python verify_F047.py` executed in this directory. `previous_criteria.py` reproduces F046's specific sufficient conditions only for comparison. In a first implementation a one-index offset in the cyclic formula was detected by the certificate assertion, corrected to w_j=C-b_((j+2) mod L), and the entire screen rerun. A standalone reproduction gave byte-identical arithmetic output (`arithmetic_recheck.log`).

* 33,513 ordered critical formats (4<=a<=20, a<=b<=40, b<=c<=min(100,(a-1)(b-1))) checked in all orientations at the expected rank. The relay certificate succeeds for 3,018 formats (107 perfect, 2,586 with r not divisible by any axis). 2,543 of these fail all three particular F046 criteria (cyclic, singleton/double, perfect fan-in) in all orientations. Counts compare sufficient criteria, not newly solved mathematical problems. The screen includes E=0 and H-divides-E simplifications.
* 15,335 exact tree composition/edge checks: all two-way splits for 2<=M<=20; all three-way splits for 5<=M<=14. Each leaf and pair is checked, and requested destination counts are verified. 315 arithmetic checks for the arbitrary-rational family (2<=K<=15, all 1<=j<K, three m values). 100 explicit parity family arithmetic checks separately run. These are regressions, not substitutes for the proofs.
* Both GF1009 and GF1013: eight ORIGINAL dense Jacobian tests (four formats per field): 6x9x9,r23 rank486; 8x11x8,r29 rank704; 8x10x13,r36 rank1040; 8x14x12,r42 rank1344. In sorted orientation the latter two nonordered formats are 8x8x11 and 8x12x14 respectively. All ranks equal ambient dimension. 580 actual cross-column identities at accepted finite epsilon, and all hierarchical polynomial leading differences checked.
* Four actual compressed-Jacobian tests: 8x16x23,r66 rank2944 and 12x16x26,r96 rank4992, both primes. Compression eliminates the scalar pair evaluation rows exactly: each of c slices lies in their nullspace of dimension d; the original residual equations use actual z_i, not only their leading terms. Hence the original rank is c times the scalar rank plus compressed rank. These are actual rank certificates, but not direct dense J computations. Two further LIMIT checks of 14x26x38,r182, all 38 slices full rank 364 in each field, not actual finite epsilon Jacobian checks. The accepted limit systems across all 14 cases total 258 slices. Accepted actual epsilon=2 everywhere. 8x10x13 over GF1013 required a second factor sample after the first limit sample failed; all other cases succeeded at first sample.
* No lean or lake executable in the container, no formal kernel acceptance or official PR change. Current conjecture listing verified in the original formalization. Local F046 original note and archive verified by SHA256; F046 remote creation/readback had timed out/429 in the previous session. At the start of this session the shared ledger and index were fetched at their F045 heads, F046 remote proof read returned 429. A ledger repair and publication attempt is made separately and must be reported according to actual tool responses.

References: S. Friedland, On the generic and typical ranks of 3-tensors, Linear Algebra and its Applications 436 (2012), 478-497, DOI 10.1016/j.laa.2011.05.008, arXiv:0805.3777, Conjecture 5.1. FormalConjectures `isGenericRank_of_le_critical`, https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical (open at verification). The earlier F046 method sends each source group to one coordinate. The proof here generalizes that transfer to hierarchical pair partitions and relay routing. The full original conjecture remains unproved.
