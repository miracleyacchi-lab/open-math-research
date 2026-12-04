# Interpolation modules and freely prescribable moment relations

2026-12-04 JST. Target `Arxiv.0805.3777.isGenericRank_of_le_critical`.
Start ledger blob `b02e70627e8a93a540025348f60b49a939a52f92`, source `de4c0efe6f5b15b0994c9d4acdd21c450c700c8e`. Read the shared workflow, verification rules, and middle-ratio-moment-chains/PROOF.md (blob `5cc55a383ead54ece135b26795fa0c394bc383e2`). This is a paper theorem about a restricted auxiliary model, with an exact obstruction to using it for every format. The application to actual Segre normals uses the previous multiple-cut and graph-cut constructions. Neither the unrestricted corrected base rank nor Friedland's conjecture is proved here. No literature priority claim.

## 1. Definitions and the exact theorem

Over C let 1<=n<=b, 2<=f<=b, H=f-1. The target nodes (v_j,w_j), j=1,...,b, have pairwise distinct v_j. The first n are the selected source nodes. Write P_t for polynomials of degree <t (P_0=0); identify P_t with its evaluation space when t<=b. Fix the polynomial specialization F=P_(H+1). For G a k by n coefficient matrix, let Phi0 be the expanded map on n polynomials R_i in F with R_i(v_i)=0:

    Phi0(R)_l = (sum_i G_li R_i, sum_i G_li (K_i hadamard R_i)),
    K_ij=(w_j-w_i)/(v_i-v_j) for i!=j, K_ii=0.

The domain has dimension nH. In the middle ratio 2k<n<3k put

    m=3k-n, p=[2H-1-b]_+, J2=min(H,2p), J=min(H,2p+min(p,2)).

The new exact generic polynomial-specialization theorem is

    if k>=3m, dim ker Phi0 = kp-mJ.                      (1)

No divisibility or parity condition. This is the generic maximum rank *within the polynomial F family*, not an assertion about all f-planes F. For every 2k<n<3k we also prove the following upper bound on the generic kernel:

    dim ker Phi0 <= kp-Lambda,
    if k>=2m: q=min(m,k-2m), Lambda=(m-q)J2+qJ;
    if k<2m:  q=k-m,        Lambda=(m-q)p+qJ2.           (2)

The prior moment-chain bound remains valid; take the minimum of the two kernel upper bounds. We prove the statements by exact polynomial interpolation and rank-open arguments, not from numerical sampling.

## 2. An exact interpolation module lemma

Consider the space of polynomial pairs

    U_H = {(P,C): P in P_(H-1), C in P_H,
                    C(v_j)=w_j P(v_j) for all j}.

Define X(P,C)=P, Y(P,C)=vP, Z(P,C)=C in P_H. For generic nodes dim U_H=p. Indeed the b equations on coefficients have rank min(b,2H-1): specialize w_j nonzero at H-1 positions and zero elsewhere; the evaluations of P at those positions are invertible, and those of C on the complement have rank min(H,b-H+1). The claim follows by the corresponding nonzero minor. For H=1 the pair space is zero. We claim the two exact generic sum dimensions

    dim(XU_H+ZU_H)=J2,
    dim(XU_H+YU_H+ZU_H)=J.                              (3)

For the upper bounds, each map X and Z has image dimension at most p, and Y also. When p>0, identify U_H with its P image (C is uniquely determined by its values, since H<=b). Its intersection with v times that image has dimension [2H-3-b]_+=[p-2]_+. To see this, a common element vP requires both P and vP to be first components of such pairs. This imposes deg P<H-2 and deg C<H-1. The second assertion follows since vC has degree at most H<b and must have the same evaluations as a polynomial in P_H. Conversely these lower degree conditions suffice. The same support specialization of w proves the generic dimension of this smaller interpolation space. Thus the dimension of the sum of X,Y images is 2p-[p-2]_+; adding Z increases it by at most p. This gives (3)'s upper bounds, including p=0.

Here is a simultaneous lower-bound construction valid in all degrees. Let

    d1=floor((b+1)/2), d2=ceil((b+1)/2).

Choose polynomials A_i,B_i with deg A_i<=d_i-1, deg B_i<=d_i (i=1,2). In their affine coefficient space impose that Q=A_1 B_2-A_2 B_1 has degree b, b distinct nonzero roots, and A_1 has no root in common with Q. These are nonempty polynomial-open conditions: take A_1=v^(d1-1), A_2=1, B_1=1, B_2=v^d2, so Q=v^b-1. At the roots v_j of Q put w_j=B_1(v_j)/A_1(v_j). Then both pairs (A_i,B_i) satisfy the interpolation conditions.

Every (P,C) in U_H is uniquely a combination (A_1,B_1)q_1+(A_2,B_2)q_2 with q_i in P_(H-d_i), interpreted as zero if H<=d_i. For proof, invert the two by two polynomial matrix. Both Cramer numerators vanish at every root of Q, so Q divides them. The degree of the first numerator is at most d2+H-2 and the degree of the second at most d1+H-2. Since b=d1+d2-1, division gives deg q_i<=H-d_i-1. The converse is immediate from the degree bounds. In particular if t_i=[H-d_i]_+, then t_1+t_2=p, and the number of positive t_i equals min(p,2), because the d_i differ by at most one.

Now XU+ZU is the sum of A_i P_(t_i), B_i P_(t_i) for active i. The three-image sum is the sum of A_i P_(t_i+1), B_i P_(t_i). The desired maximal rank minors are polynomials in the coefficients of A_i,B_i. Each can be witnessed by assigning those polynomials monomials. For each indicated interval of length l, its first monomial exponent is freely selectable in [0,H-l] by the corresponding degree bound. Given finitely many intervals, we can make their union have size min(H,sum l): place successive intervals immediately after the occupied initial interval as long as they fit; if the next would overrun, place it ending at H-1. Thus the monomial columns give respectively J2 and J independent coefficients. The two nonzero minor conditions intersect the nonempty open Q conditions above, since the coefficient parameter space is irreducible. In that intersection the Q roots and w values give actual interpolation nodes. Consequently the asserted rank lower bounds are attained at some actual nodes. Rank on the generic constant-dimension interpolation charts is a minor-open condition; hence (3) holds simultaneously for generic nodes. No generic independence of arbitrary subspaces is assumed.

## 3. Arbitrary generic moment relations are realizable

Write R_i(v)=(v-v_i)p_i(v), p_i in P_H. Define the moment polynomials

    P_l=sum_i G_li p_i,
    B_l=sum_i G_li v_i p_i,
    C_l=sum_i G_li w_i p_i.

Their coefficients lie in the image of M=[G;G D_v;G D_w], a 3k by n matrix. Generically M has rank n. We need more than this rank: for a generic m by 3k relation matrix R=[R_0,R_v,R_w] and generic nodes we can find actual columns G_i whose M has image ker R.

For each selected i choose G_i in ker(R_0+v_i R_v+w_i R_w). This forces the moment column (G_i,v_i G_i,w_i G_i) into ker R. On the open where each of these m by k matrices has full row rank, parametrize its kernel by choosing a nonzero m-column pivot minor and free coordinates for G_i. We show there is a nonempty rank-open condition on this incidence chart where the moment columns span all n dimensions of ker R.

Take s=n-2k positive chains of lengths ell_i summing to k; their total relations sum(ell_i-1)=k-s=m. For each chain use relations C_j-P_(j+1)=0 between adjacent positions. At every (v,w) these relation rows have full rank m (successive variables have coefficient -1), and their kernel contains the chain vector (1,w,...,w^(ell_i-1)) supported in that chain. Assign 2ell_i+1 source nodes to each chain and G_i equal to that vector. Their moment columns have full rank 2ell_i+1 within the chain: the independent moments are w^0,...,w^ell_i and v w^0,...,v w^(ell_i-1). Specializing v=w^(ell_i+1) and distinct w proves the Vandermonde minor nonzero. Nodes can be chosen distinct also across chains, by avoiding finitely many equalities. Thus the combined rank is exactly n and R has rank m. Choose the per-node pivot charts at this witness. The entries of R, nodes, and the free coordinates of each G_i parametrize an irreducible open affine chart; the full moment rank holds on a nonempty open in it. It follows that ANY nonempty open rank condition in the independent R and node variables can coexist with actual moment columns spanning ker R. In particular, when k>=3m the vertical stack [R_0;R_v;R_w] has rank 3m on a nonempty open, and (3) is a nonempty open in the same node variables. This reasoning is an existence argument on common parameters, not a claim that every prescribed relation matrix is realizable.

## 4. Reduction to a smaller relation map

The first output of Phi0 is vP_l-B_l, and the second output has values C_l(v_j)-w_j P_l(v_j), including the selected diagonal (where R_i(v_i)=0). If Phi0=0, the first output forces B_l=vP_l as a polynomial and P_l in P_(H-1); the second forces (P_l,C_l) in U_H. Conversely these conditions make the outputs zero. The moment coefficient image is ker R, so the only additional conditions are

    R_0 P + R_v(vP) + R_w C=0 in (P_H)^m.

Since M has full column rank, a tuple of moments satisfying those conditions determines the original p_i uniquely, coefficient by coefficient. Conversely every original kernel element gives these moments. Thus its kernel is exactly the kernel of

    T=R_0 tensor X + R_v tensor Y + R_w tensor Z : U_H^k -> P_H^m.

In particular dim ker Phi0=kp-rank T. The image is contained in (XU+YU+ZU)^m, so rank T<=mJ generically. If k>=3m and the vertical stack of coefficient matrices has full row rank, the map from U_H^k to three independent copies of U_H^m induced by that stack is surjective. Composing with the three images into P_H^m has rank exactly mJ. The generic realization in section 3 proves attainment at actual G and nodes. This proves (1); the upper bound also holds on the generic polynomial-model parameter chart, so this is its exact generic rank.

For (2), first choose unrestricted R to route two distinct source variables through X and Z into a relation row, giving J2 independent output dimensions, or three through X,Y,Z giving J dimensions, or one through X giving p. For k>=2m, use two variables for each row and a third for q=min(m,k-2m) rows; otherwise use one per row and a second for q=k-m rows. All variable groups are disjoint. The chosen rank Lambda is therefore witnessed by a nonzero minor in R and nodes. Section 3 permits generic actual moment columns simultaneously, so (2) holds for the actual polynomial Phi0, even though the special routing matrix alone need not be realizable. No claim of exactness when k<3m.

## 5. Consequences for actual flexible normals

Use the earlier multiple-cut realization and graph/cut theorem, in the stated domain 4<=a<=b, 2<=h<=b-2, d=a+b-2+h, r=ab-d, n<=b. For an allowed integer u in 1..min(a-3,b-h-1) put H=h+u, f=H+1, A=a-3-u. The polynomial F containing ones is admissible in that construction. Its independent cut/graph variables and spectral opens yield actual rank at least

    min(nh, nH - min(D_chain,kp-Lambda)+kA),

where D_chain is the prior chain kernel upper bound. The exact formula for the maximum in this polynomial-F flexible family when k>=3m is min(nh,nH-kp+mJ+kA), by the generic graph/cut theorem. The upper bound follows even without that theorem: restriction to smaller source spaces cannot increase rank and extra rows can add at most kA. The prior graph/cut theorem applies to the polynomial family as well (irreducible node/G parameters, permutation symmetry of selected source labels and target coordinates, independent realizable functions and cuts).

Example a=5,b=27,h=16,n=23,k=8,u=2 gives H=18,p=8,m=1,J=18. Kernel exactly 46, previously D_chain=48. Independent cuts have nu=46; A=0. Thus rank nh=368, matching kd. This is an actual batch theorem, not a claim about every original format with these a,b.

## 6. An unbounded perfect-family obstruction to all bounded polynomial batches in this orientation

Let arbitrary integers a>=4, k>=4, n=3k-1, t=n-k=2k-1, U=a-3. Choose an integer p0>=3a and set

    h=k*p0, b=t*p0-a+2, d=n*p0, r=ab-d.

Then 2<=h<=b-2, a<=b, n<=b, and d=a+b-2+h; nh=kd. All u=1,...,U are allowed (b-h-1>=U). For each u put H=kp0+u, A=U-u. The interpolation dimension is p=p0+2u+U>=2, and H>2p+2 since (k-2)p0>5U+2. As m=1 and k>=4, the exact formula gives D_poly=(k-2)p-2. Even with arbitrary independent cuts and extra graph coordinates, the rank is at most nH-D_poly+kA. Relative to the needed injection rank nh, the remaining deficit satisfies

    D_poly - n*u - k*A = (k-2)p0 - 2U - 2 - 3u > 0.

Therefore NO choice of u, G or nodes within this polynomial multiple-cut family gives an injective batch at this ratio, despite the dimension condition. This is a proved characteristic-zero generic upper bound for this restricted family; since the polynomial model rank is generically maximal and its domain dimension is constant, no exceptional specialization can improve it. It is NOT a defect of arbitrary actual Segre normals or a counterexample to Friedland.

For actual global perfect formats, choose p0 additionally with k*p0 == -(a-2) mod n. Such arbitrarily large p0 exist since gcd(k,n)=1. Then r=a(t*p0-a+2)-n*p0 is divisible by n, and c=(r/n)*t is integral. Put K=r-c=r*k/n. We have Kd=rh, hence r(a+b+c-2)=abc. Also c>b: indeed n(c-b)=t*(ta-2n)*p0-(ta-n)*(a-2), ta-2n>=2k-2>0, (ta-n)/(ta-2n)<=3, and t*p0>3(a-2). Since r=(a-1)(b-1)+1-h, c<r<=(a-1)(b-1). Thus these are sorted critical perfect formats, and all three axes can grow. In the orientation (a,b,c), any disjoint batch decomposition using the exact global budget K must be perfect in each batch: n_i*h=k_i*d, since their nonnegative slacks sum to zero. Coprimality gives (n_i,k_i)=(q*n,q*k) with q>=1. For those with n_i<=b, m_i=q and the same exact polynomial formula applies; the positive deficit above is multiplied by q. Consequently even allowing different u in each batch, NO disjoint bounded-batch proof using only the polynomial multiple-cut model can reach this perfect budget. This does not exclude other F, other orientations, hybrid constructions, or genuine shared-batch gluing. Example (a,k,p0)=(5,4,24) yields (a,b,c;r)=(5,165,357;561).

## 7. Remaining tasks and status

The earlier unrestricted base rank conjecture concerns arbitrary F, NOT only P_(H+1). The polynomial obstruction is a reason not to seek arbitrary-ratio maximal rank by varying only G or by improving polynomial chains. It does not falsify the earlier unrestricted corrected formula. The remaining full-rank transfer must exploit nonpolynomial F or a different actual normal realization; large h, n>b and global shared-budget gluing remain open. No new Lean kernel acceptance or official submission. See AUDIT.md for the tests actually executed and their limitations. Sources: Friedland https://arxiv.org/abs/0805.3777 ; exact target https://lefttosolve.com/p/Arxiv.0805.3777.isGenericRank_of_le_critical ; prior shared proofs middle-ratio-moment-chains, displacement-graph-cut and multiple-cut-gale. The general results about unrestricted polynomial matrix coefficients in the literature do not automatically apply to this constrained three-map system; no such result is used.
