# Two-sided saturated marked chart and alternating-path carry construction
2026-12-04 JST. Partial mathematical result for `Arxiv.0805.3777.isGenericRank_of_le_critical` and R3.H3. This is not an official solution or a Lean-verified theorem. All vector spaces are over C. The preceding repeated-row chart and its archive were inspected; the new two-sided chart, path construction, and packing criterion are proved below. No novelty claim relative to the mathematical literature.

## 1. General chart, without a one-axis mark bound
Let A=C^a, B=C^b, h=a+b-2, 1<=r<ab, K=ab-r>=h, delta=K-h. Take any set of s<=r distinct cells M in an (a-1) by (b-1) rectangle of the a by b array. Reserve the unused row p* and column q*. Enumerate the marks (p_i,q_i), i=1,...,s. Choose pairwise distinct t_i and pairwise distinct u_i. The marked pairs are

    x_i(eps)=e_{p_i}+eps t_i e_{p*},
    y_i(eps)=f_{q_i}+eps u_i f_{q*}.

The remaining r-s pairs are ((U_p^j)_p,(V_q^j)_q), j=0,...,r-s-1, where all products lambda_pq=U_p V_q are nonzero and pairwise distinct. Write W_eps for the span of the r products, and N_i(eps) for the annihilator of W_eps+A tensor y_i+x_i tensor B in (A tensor B)^*. At eps=0 the s marked coordinates vanish, and the moment conditions on the remaining ab-s coordinates have rank r-s by the Vandermonde determinant. Thus W_eps has rank r near zero.

For a mark i, write S_i={q:(p_i,q) is marked}, T_i={p:(p,q_i) is marked}. In W_eps^ann, for eps!=0 the full normal equations are equivalent to the following h extra equations:

* F(x_i,f_q)=0 for q not in S_i;
* F(e_p,y_i)=0 for p not in T_i;
* F(e_{p*},y_j)=0 for all j!=i with p_j=p_i;
* F(x_j,f_{q*})=0 for all j!=i with q_j=q_i.

Proof: full normal equations imply the first two lists. For a same-row mark j!=i, subtract F(x_i,y_j)=0 from the marked equation F(x_j,y_j)=0. Their difference is eps(t_j-t_i) F(e_{p*},y_j), hence the third list. Likewise subtract the same-column normal evaluation from its marked equation to obtain the fourth list. Conversely, the third list and the marked equations give F(x_i,y_j)=0 for all other marks in that row. Since q* is unmarked, the first list gives F(x_i,f_{q*})=0; substitution yields F(x_i,f_{q_j})=0. The own marked equation and the same auxiliary equation yield the missing row equation at q_i. The column argument is identical, using p*. Thus the full original equations hold. No division by eps is made at eps=0: it is the modified system that is extended to zero.

The modified system at zero sets the following additional coordinates to zero:

    C_i = {(p_i,q): q not in S_i}
          union {(p,q_i): p not in T_i}
          union {(p*,q): q in S_i except q_i}
          union {(p,q*): p in T_i except p_i}.

All are unmarked and all four lists are disjoint. The first two cannot intersect because (p_i,q_i) is marked; the third and fourth avoid (p*,q*) because p*,q* are unused. The other potential intersections would require p=p_i or q=q_i in the explicitly excluded sets. Their count is

    (b-|S_i|)+(a-|T_i|)+(|S_i|-1)+(|T_i|-1)=h.

Let Omega be the unmarked cells and w_lambda=1/product_{mu in Omega,mu!=lambda}(lambda-mu). Lagrange interpolation's leading coefficient identity gives sum w_lambda lambda^j=0 for 0<=j<=|Omega|-2. Consequently H -> (w_lambda H(lambda)) on Omega, zero on the marks, maps polynomials deg H<K isomorphically onto W_0^ann: this map satisfies all r-s moment equations (largest exponent is (K-1)+(r-s-1)=|Omega|-2), is injective by evaluation at distinct nodes, and the dimensions agree. If r=s there are no moment equations and the same interpolation is valid. Evaluation at the h distinct nodes from C_i is independent because K>=h. The modified system has rank r+h at zero and exactly r+h equations, so a nonzero pivot minor gives a kernel basis regular at zero for each mark. Likewise W_eps^ann has a regular basis. Thus the true normal spaces have, in a common regular coordinate chart, the limits

    N_i^lim = P_i(z) C[z]_{<delta},
    P_i(z)=product_{(p,q) in C_i}(z-U_p V_q).             (1)

For any fixed weights g_i in any finite-dimensional space, any rank witnessed by the weighted polynomial spaces P_i C[z]_{<delta} is witnessed by the genuine normals for some eps!=0. We can first compute a nonzero coefficient minor at possibly colliding products U_p V_q: the coefficients of the P_i are polynomial in U,V. Multiply that minor by the product-node discriminant and by all U,V. This is a nonzero polynomial (the discriminant is not identically zero, e.g. choose distinct powers with disjoint exponent sums). Choose values with nonzero product, then pass to the regular eps chart. In particular we never use a singular interpolation map at colliding products or choose arbitrary subspaces of enlarged normal spaces.

This lemma allows up to min(r,(a-1)(b-1)) marks, including arbitrary cycles or both repeated rows and repeated columns. It does not assert that arbitrary such marked charts attain maximum weighted rank.

## 2. Parameters and a general packing theorem
Put R=(a-1)(b-1), h=a+b-2, delta=R+1-r, K=ab-r=h+delta, v=h-delta, k=r-c, e=r-2k. Assume

    7<=a<=b, 1<=c<r<R, e>0,
    2<=v<=2+floor((a-6)/2).

Then delta>v and n>=1 in delta=nv+w, 0<=w<v. We use k bins (coordinate Gale vectors), each having two pure marked labels. A carry is one of the remaining e labels. For a cluster of m carries let L_m=ceil(m delta/v)=mn+ceil(mw/v).

An admissible cluster is either:

* m=1, with L_1+3<=b and 2L_1+1<=r; or
* m>=2, w>0, with m choices (eta_i,l_i) in {0,1} times {0,...,n} such that the integer intervals [(a-2)eta_i+v l_i, (a-2)eta_i+v l_i+w-1] are pairwise disjoint. Put p=1+sum_i(1_{l_i>0}+1_{l_i<n}). Require L_m+p+m+1<=b and 2L_m+m<=r.

The simple sufficient column bound L_m+3m+2<=b implies the latter column condition. For w=0 individual carries suffice when this method applies.

**Theorem.** If e has a partition into admissible cluster sizes m_j with sum_j L_{m_j}<=k, then r generic rank-one tensor tangents span C^{a x b x c}. Hence generic rank <=r, and equality follows when r=ceil(abc/(h+c)). No finite base certificates are needed for this theorem.

In particular the uniform cluster scheme e=qm+s, 0<=s<m, works whenever m<=e, the interval choices exist, the conservative column bound holds for m>=2 (and its inherited subclusters), and en+q ceil(mw/v)+ceil(sw/v)<=k, with the mark-count bound. For m=1 use the first admissibility rule. A smaller subcluster inherits disjoint intervals and has no greater conservative column or mark budget (and m'=1 uses L_1+3). The more general theorem needs only the actual chosen partition, not a common cluster size.

## 3. Alternating paths of marks: simultaneous pair quotients
Let B0=a-6 and D=B0-(v-2). Our range implies D>=1 and D>=v-2. Reserve six distinguished rows: two for even edges, two for odd edges, one for carries, and the unused spare row. Assign their U values as T^{-M},T^{-3M},T^{-5M},T^{-7M},T^{-9M},T^{-11M}, respectively, with T=2 and M>=10(bD+a+1). The remaining B0 rows have U values T^0,...,T^{B0-1}.

A path of d>=1 bins uses d+1 columns with V=A T^{jD}, j=0,...,d. On each consecutive column edge, put one mark in its left column and one in its right column. On even edges use the first two distinguished rows in order; on odd edges use the next two in order. Different paths use disjoint columns. Each carry has its own singleton column, marked in the carry row. At least one further singleton column is the unused q*. All leftover columns are unmarked singleton blocks. The bases A of paths and singleton columns are chosen positive and sufficiently separated so product ranges of different blocks are disjoint. This is always possible by making their scales sufficiently far apart; the limiting scale construction below preserves it for small positive parameter.

For any edge with left column x, right column y, and marks in rows p,q, the marked row sets of columns x,y are disjoint: the other possible mark at x is in the right row of the opposite edge color, and at y in the left row of that opposite color. The marked column sets of rows p,q are disjoint globally, because edges of the same color are never adjacent in a path. In particular the two cross cells (q,x),(p,y) are unmarked.

Using (1), the two corresponding P polynomials have gcd exactly the monic squarefree polynomial F_j with roots

    V_x T^D,...,V_x T^{B0-1},  U_q V_x, U_p V_y.        (2)

Here the progression list is empty for v=2. To verify equality with the gcd, use the following classification of every root in (1). At a non-distinguished row, each polynomial has just a root from its own marked column, because such a row has no marks. The shifted progression windows overlap in exactly B0-D=v-2 roots. Different distinguished rows cannot coincide within a path block, by the exponent separation; nor can different blocks coincide. The spare row contributes roots exactly at the columns marked in its associated row (including its own column), which are disjoint for the two endpoints. The distinguished endpoint row p contributes row roots to the first polynomial and its column root U_p V_y to the second, since p is not marked in column y. The only common root of this type is U_p V_y; the same argument applies to q. For every other distinguished row, the column root of each polynomial is at its own marked column if the row is not marked there, or at q* by the fourth list of C_i if the row is marked there. The two marked row sets are disjoint, so these roots cannot coincide. Equivalently, at the auxiliary column q*, the distinguished row indices contributing roots to each polynomial are exactly the marked row set of its own column; those sets are disjoint. These arguments also show that the roots within each endpoint polynomial are simple. Thus (2) accounts for all common roots and deg F_j=v.

For successive edges the progression overlap windows are disjoint because D>=v-2; for nonadjacent edges this is also true. Cross roots are distinct across edges of different colors by the disjoint row exponents, and across edges of the same color by distinct columns. Hence all F_j have pairwise disjoint roots. Every carry polynomial is nonzero at all these roots: at path columns it only has roots in the carry row, and its own-column and same-row replacements occur in singleton carry columns. These roots belong to different distinguished row exponents or disjoint blocks. This proves the needed pair and carry properties for arbitrarily many bins subject to the column budget. In contrast to the earlier repeated-row chart, L consecutive bins can use only L+1 columns, not 2L.

Write the two polynomials of bin j as F_j A_j and F_j B_j, with deg A_j=deg B_j=h-v=delta and gcd(A_j,B_j)=1. Their degree-<delta multiples are independent: A_j H+B_j J=0 implies A_j divides J, so J=0 and H=0. The sum is therefore F_j C[z]_{<2delta}, by inclusion and equal dimensions. Because K=2delta+v, the quotient in C[z]_{<K} is exactly evaluation at the v distinct F_j roots. No general-position assumption on unrelated abstract subspaces is used.

## 4. Carry clusters, including shared bins
For one carry use one path of L_1 bins. Its image in the bin quotients is evaluation of P_i H at L_1 v distinct nodes where P_i is nonzero. Vandermonde interpolation gives rank delta. This uses L_1+1 path columns, one carry column and one spare column. For m>=2 with w>0 use n private bins per carry, plus B=ceil(mw/v) shared bins. Give each carry weight 1 on its private bins and all B shared bins, zero elsewhere. For carry i, put l_i of its private bins in one path tending to zero (omit if empty), and n-l_i in another path tending to infinity (omit if empty). The B shared bins form one fixed path. There are p paths, L_m bins, hence L_m+p columns for the paths, m for the carries, and one spare. The total column bound is exactly the one in section 2. Set the carry singleton base to tend to zero if eta_i=1, otherwise infinity; all leftover and spare columns tend to infinity.

Choose distinct positive and negative integer powers of a small positive parameter tau as path/singleton bases, with a fixed positive base for the shared path. Internal path ratios remain T^D. For small enough tau all distinct blocks have separated product ranges. After the private bin evaluations, the remaining polynomial of carry i is H_i=A_i(z) J_i(z) where A_i is the product of the n private F_j, and deg J_i<w, since the private roots are distinct and P_i does not vanish there. Private rank is exactly nv per carry.

Normalize factors with infinite roots by dividing by minus the root; this is a nonzero scalar rescaling of whole polynomial columns. A root going to zero gives z. Let C_low be the total number of low carry columns and P_low the total number of low path columns. For carry i the low row roots number C_low+P_low-eta_i: in each other column there is one row root, possibly replaced by a spare-row root in another carry column. Its own column is unique among marks, so it contributes a-1 low column roots if eta_i=1. Thus

    normalized P_i(z) -> z^{C_low+P_low+(a-2)eta_i} C(z),
    normalized A_i(z) -> z^{v l_i},

where C(z) is the same product of the carry-row roots in the fixed shared path for every i. C is nonzero at all shared evaluation nodes. The carry normal spaces are not being varied independently: these limits arise from the explicit common U,V and chart (1). After common invertible row scaling, the residual shared evaluation matrix tends to evaluations at Bv distinct positive nodes of the monomials z^{(a-2)eta_i+v l_i+j}, 0<=j<w. By the interval hypothesis their exponents are distinct. Any t distinct nonnegative powers are linearly independent when evaluated at t distinct positive nodes: a nonzero real linear combination has at most t-1 distinct positive roots, by induction on t after dividing by the lowest power and differentiating (Rolle's theorem). The determinant is real; if singular over C it would be singular over R. Hence any selected square t-by-t submatrix of this generalized Vandermonde with t exponents and t distinct positive nodes is nonsingular. Here Bv>=mw, so shared rank is mw and the total additional rank is m delta. A minor nonzero in the normalized limit remains nonzero for some finite tau>0. Combining the bin pair ranks and the carry quotient ranks gives (2L_m+m)delta. Section 1 transfers that witness to genuine marked normal spaces for distinct product nodes and eps!=0.

## 5. Global assembly and dominance
For r generic pairs x_i,y_i, W=span(x_i tensor y_i) has dimension r because rank-one products span A tensor B. Each normal space N_i=(W+A tensor y_i+x_i tensor B)^ann in W^ann has dimension delta: after factoring out x_i and y_i, the remaining r-1 evaluations of rank-one products in (a-1)(b-1) coordinates have generic rank r-1. For two distinct labels the common normal dimension is max(0,(a-2)(b-2)-(r-2))=max(0,2-v)=0, by the analogous quotient after factoring out both independent x and y pairs. This deals with unused bins. These statements follow by choosing the other points to have independent images when possible, since rank-one products span each quotient; the nonvanishing minors are open conditions.

Choose r-by-k matrix G of rank k with rows g_i, and a surjective map Z:C^r -> C^c with kernel im G, columns z_i. Set E=sum_i N_i tensor g_i in W^ann tensor C^k. Modulo W tensor C^c, the tensor tangent map is sum_i D_i tensor z_i, where D_i is the image of A tensor y_i+x_i tensor B in Q=(A tensor B)/W, the annihilator of N_i. Its domain is direct sum_i D_i of dimension rh. A kernel element is a tuple in Q tensor im G, uniquely represented through 1 tensor G as an element of Q tensor C^k; it belongs to direct sum_i D_i exactly when it annihilates E. Hence kernel dimension kK-dim E. The full tangent dimension is

    rc+rh-kK+dim E = abc-r delta+dim E.                  (3)

For the cluster partition, give two labels to each of k bins, whose g_i are that coordinate basis vector; the e remaining labels are carries. Choose disjoint L_m sets of bins for each cluster, and weights as in section 4. Each local witness constructed in sections 1-4 gives a nonempty Zariski-open condition on the common ordered r-pair parameter space: a suitable weighted rank minor in a regular normal basis is nonzero. For any fixed cluster these special witnesses may differ, which causes no problem: the parameter space is irreducible, so a finite intersection of nonempty opens is nonempty. Unused bins also have independent pairs by the preceding generic common-normal formula. The ranks add because clusters use disjoint coordinate bins. Thus dim E=r delta, G has rank k because of the pure coordinate rows, and (3) proves full tangent rank. Over C a full derivative of the polynomial sum of r simple tensors gives dominance, whose constructible image contains an open subset. The lower generic rank bound comes from the dimension r(a+b+c-2) of the parameter image at most, so equality holds if r is the expected ceiling. Full tangent at a third width projects to all smaller widths; this is the plateau principle used for R3.H3.

## 6. Exact integer planner, rather than uniform-size packing
The intervals of section 2 have equal integer length w. Sort all 2(n+1) allowed intervals by start (equivalently end). For fixed cardinality m their minimum total private path cost is a weighted interval scheduling problem with weight 1_{l>0}+1_{l<n}. The recurrence considers either excluding the last interval, or including it and taking a solution on the prefix whose endpoints are strictly before its start. It is exact by that dichotomy. For each m this computes the least possible column cost in this path model. Keep precisely the cluster sizes satisfying the two budget tests; include the one-carry rule separately. Then define f(0)=0 and f(t)=min_{admissible m<=t}(L_m+f(t-m)), with infinity for an empty minimum. Induction on t by the last cluster proves that f(e) is the minimum number of bins in the proved path-cluster model. Thus f(e)<=k is a sufficient condition for the original upper bound, and the planner gives an exact integer decision for this restricted model. It is not an equivalence to the full tensor problem.

## 7. A structural obstruction to using only marked points
The general chart from section 1 is not by itself a universal construction. If all r points are marked cells (s=r<R), with the reserved row and column as their only perturbation directions, choose an unmarked cell (p,q) in the (a-1) by (b-1) interior. Let d_p,d_q be the number of marks in its row/column. The coordinate functional F at this cell annihilates W. For every marked point except those in this row or column, F also annihilates its two matrix tangent directions, even for nonzero eps: its row/column coordinates are supported only at its own mark row/column and the reserved ones. If c>d_p+d_q, take a nonzero functional ell on C^c annihilating the third factors of the at most d_p+d_q exceptional labels. Then F tensor ell annihilates every tensor tangent direction, so full tangent rank is impossible. In particular d_p<=b-2 and d_q<=a-2, so c>a+b-4 always obstructs this all-mark chart when r<R. This is an obstruction to a restricted construction, not a counterexample to Friedland's conjecture. The extra moment points in section 1 are important.

## 8. Status and remaining gaps
The two-sided chart is general, but the alternating-path theorem only applies in its stated v-range and with an admissible cluster partition; it does not cover arbitrary a,b,c, especially delta>=h and cases where all admissible paths/partitions fail. The integer planner does not remove the need for actual normal-space rank constructions. A next step is to use the general chart with more general marked graphs, overlapping evaluation sets and higher-order transfers (rather than adding fixed congruence classes), or to prove a general weighted polynomial independence theorem for the root sets (1) with the multiplicative restriction lambda_pq=U_p V_q. The naive all-mark variant is ruled out in section 7. Formalize the full saturated kernel equivalence, interpolation, path root characterization and weighted assembly in Lean. Current Lean module contains only elementary supporting candidate lemmas and is not compiled. No official one-file solution was produced. Original source: https://arxiv.org/abs/0805.3777 (abstract page verified this run); precise target IDs and assumptions from prior saved TARGET.md, not a fresh GitHub or official checker verification. No remote communication or submission; no novelty priority established.
