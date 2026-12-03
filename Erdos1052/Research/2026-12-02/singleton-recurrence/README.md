# Erdős 1052 — singleton-frontier recurrence and a bounded-return exponent cap

Run started 2026-12-02 JST. M = mathematical proof with cited theorem; C = exact executed regression/certificate; O = open. **Original H2 absolute upper bound remains unproved.** The new hypothesis on the recurrence of a singleton high frontier is strictly weaker than the previous one-high-chain hypothesis and permits arbitrarily many leaves/branches in principle. It is NOT known to hold uniformly for all actual H2 solutions.

## 0. Provenance and sources

Live shared index request returned HTTP429 (`haproxy queue timeout`); no more API requests were made. Last retrieved index/ledger blobs 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e are historical, not asserted current. Exact H2 target b4cacd7f1dd8fc29de375938c713eb77fdb3a623 and pinned upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8 from previous work. Read local reverse_ray_20261202/README.md and verified its eight SHA256SUMS entries. Prior single-ray theorem and its computation are not counted as new. The proof below uses its elementary irrationality theorem, plus the following external result checked in the original paper: J. H. Evertse, *On sums of S-units and linear recurrences*, Compositio Mathematica 53 (1984), 225–244, Theorem 2, equations (13),(14), printed p.228, and norm definition (2) p.226. https://archive.numdam.org/item/CM_1984__53_2_225_0/ ; PDF https://www.numdam.org/item/CM_1984__53_2_225_0.pdf .

Specialization used: fix a finite set S of rational primes, an integer k>=1 and epsilon>0. If nonzero integers z_1,...,z_k have prime factors only in S, and no nonempty subsum vanishes, then

    |sum z_i| >= c(S,k,epsilon) (max |z_i|)^(1-epsilon).

This follows from Theorem 2 with K=Q, the set of places S union {infinity}, T={infinity}, because each integer S-unit has product of its absolute values over those places equal to 1 and the norm is max |z_i|. The constant is positive; no effective numerical value is used. Coefficients are included in the finite prime set, not silently treated as {2,5}-units. No claim of literature-wide novelty or Lean formal verification. Original problem remains open according to https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052 (public pages checked); Graham's squarefree-odd-part theorem is not used in the new proof.

## 1. Forest definitions and uniform tail (M)

An ordinary forest consists of distinct primes other than 2,5; for every vertex p,

    p+1 = m_p prod(children p), m_p=2^h 5^t, h>=1,t>=0.

All ordinary prime factors of p+1 occur exactly once, all are included as children, and no child has two parents. The children are smaller than p. Every ordinary finite prefix formed by increasing labels is downward closed. Its roots are the vertices without a parent in that prefix, its boundary product R is their product, and F=prod(1+1/p)=N/R, N=prod m_p, exactly by cancellation. The forest may be infinite; finite prefixes always have finite downward closure. Define F as the increasing product limit.

Uniform tail bound, included for self-contained proof: choose one child for each nonleaf vertex, partitioning into disjoint upward paths from distinct leaves. Every next vertex v>=2p-1, so v-1>=2(p-1). For m>=1, the part of a path above 2^m, if nonempty, has reciprocal sum <=2/2^m. A leaf is w-1 with w=2^h5^t. The number of leaves <=2^m is <=(m+1)^2, because h,t<=m. For leaves above 2^m, the entire path reciprocal sum is <=2/(w-2)<=4/w. For 2^j<=w<2^(j+1), j>=m, at most (j+1)^2 exponent pairs are possible. Therefore

    sum_(p>2^m) 1/p <= U(m)=[10(m+1)^2+16(m+1)+24]/2^m.

We used sum_(i>=0) (m+1+i)^2/2^i = 2(m+1)^2+4(m+1)+6. This slightly coarser bound than the historical one is valid even with infinitely many leaves and gives O(log^2 z / z) for a threshold z, by taking m=floor(log2 z). In particular all such infinite products converge, and convergence is uniform under pointwise convergence of membership. For a finite prefix F_H of an infinite forest with product T, 1-F_H/T <= sum_(p>H)1/p, by the inequality for the product of factors p/(p+1).

## 2. Singleton-window theorem (M, Evertse input)

Theorem. Suppose an infinite ordinary forest has rational product T=A/B>1, with A,B positive coprime integers. For every fixed integer K>=1, there are only finitely many singleton-root prefix cuts at a vertex p such that at most K vertices lie in (p,p^2]. Equivalently, along arbitrarily large singleton-root cuts, the number of vertices in that square window tends to infinity. There is no assumed cap on total leaves, depth, mixed vertices, individual h,t, or number of components.

Proof. Assume arbitrarily large such p. At the prefix ending at p, the single root is necessarily p, and F_p=N/p with N a positive {2,5}-smooth integer. Set V=B N and r=A p-V, a positive integer since F_p<T. All further vertices are >p. Inside the window (p,p^2], no new vertex can consume two ordinary children: every available root is >=p and two distinct such labels give new parent >=2p(p+1)-1>p^2. All previously consumed roots cannot be used again. The window therefore consists of one optional unary extension of the old root p and disjoint unary paths starting from new leaves. This holds regardless of how many later branches occur beyond the window.

On the old path, let C_i be the cumulative multiplier through the i-th new vertex, s0=sum_i 1/C_i (zero if empty); 0<=s0<1. The endpoint is C_last(p-s0). On each new path j with initial leaf L_j-1>p, L_j a positive smooth integer, write C_{j,0}=1 and C_{j,i} the subsequent cumulative multipliers. Define

    u_j=(sum_(i>=0 on this path) 1/C_{j,i})/L_j,
    0<u_j<2/L_j<2/p.

Its endpoint is L_j*C_last*(1-u_j). The entire prefix through p^2 has exact product

    F_H=N/[(p-s0) J], J=prod_j(1-u_j).

An empty new-leaf product J=1 is included. Let U=sum_j u_j, Z=A(p-s0)J-V>0, and

    L=r-A*s0-V*U = Z/J + V*(1/J-1-U).

The second equality follows by substitution. The product inequalities 1-U<=J<=1 and 1/J>=1+U imply L>0. For p>=4K, U<2K/p<=1/2, so

    0<L<=2Z+8 A K^2/p,
    Z=A(p-s0)J(1-F_H/T)<=A*p*sum_(v>p^2)1/v.

By the uniform tail bound, L=O_(A,K)(log^2(p)/p). Also A*s0+V*U<=A+2AK, so for all sufficiently large p, 1<=r<=A(2K+3). This bound on r is derived, not assumed.

Expand A*s0+V*U into its at most K positive terms: A/C_i for old-path vertices; V/(L_j C_{j,i}) for leaf-path vertices. These are rational S-units for S containing 2,5, primes dividing A and B and all primes <=A(2K+3). The positive integer r is also an S-unit. The denominators before simplification are all {2,5}-smooth and <=2p^2: on old path C_i<=p^2/(p-1)<=2p; on new leaf path, C_{j,i} L_j<=p^2 L_j/(L_j-2)<=2p^2. Therefore their least common multiple D satisfies D<=4p^4 (maximal 2-part and maximal 5-part each <=2p^2), including D=1 for no terms.

Multiply the expression for L by D. This is a sum of at most K+1 nonzero integer S-units, one positive term Dr and the other terms negative. It has no nonempty zero subsum: the entire sum is strictly positive, any subsum containing the positive term is at least the entire sum, and every nonempty all-negative subsum is negative. Thus cancellation degeneracies are rigorously excluded. Evertse's inequality with epsilon=1/8 and the minimum of the finitely many constants for lengths 1 through K+1 yields

    D L >= c*(D r)^(7/8) >= c*D^(7/8),
    L >= c*D^(-1/8) >= c*4^(-1/8)*p^(-1/2).

This contradicts the proved upper O(log^2(p)/p) along unbounded p. QED. In particular the proof does not try to infer irrationality of a product of two irrational numbers. The decisive input is a short positive S-unit sum approximating an integer, with a positive gap and a polynomial denominator bound.

## 3. Bounded singleton-return property and rational-limit exclusion (M)

Fix integers B0>=3,K>=1. Consider increasing-label prefixes after each vertex >B0 is added. Call a high-prefix state good if at most one boundary root is >B0, bad otherwise. Property R(B0,K): **no K consecutive high-prefix states are bad** (a terminal bad suffix of length <K is allowed). In any nonempty high prefix the newest vertex is a high root, so good means exactly one high root. K=1 is the prior one-high-chain class. For K=2 the genuine tree with leaves 7,19 and parent 1063 (1064=8*7*19) satisfies R(3,2), but not R(3,1); branching is genuinely allowed. There is no numerical bound on the total count of leaves in this definition.

An infinite forest satisfying R(B0,K) cannot have rational product. Suppose otherwise. All low vertices whose parent exists in the entire infinite forest are eventually consumed, since there are finitely many low vertices. At sufficiently late good cuts the only remaining low roots are permanent roots of finite complete components (their descendants are smaller). Remove those finitely many components, multiplying the total product by a fixed rational reciprocal. Every sufficiently late good cut is now a singleton cut with root p equal to the largest label so far. Consecutive good cuts differ by at most K new high vertices. If infinitely many new leaves occur, there are arbitrarily late consecutive good cuts p<q with a new leaf l>p between them. Since q is the unique remaining root, both p and l are in its descendants and their first common ancestor has label >=2 p l-1>p^2. Consequently q>p^2, and there are at most K vertices in (p,p^2]. This contradicts Section 2 for the rational product of the remaining infinite forest. If only finitely many new leaves occur, there are only finitely many branches (each branching consumes at least one extra available root, whereas adding a leaf creates one). Eventually every new vertex after a good cut is the unary parent of its previous root with multiplier 2^h5^t. The old single-ray irrationality theorem from reverse_ray_rigidity_20261202/README.md excludes a rational product of that ray times the finite rational prefix. Thus all cases of R(B0,K) have been covered. No assertion that arbitrary infinite forests satisfy R(B0,K).

Two further facts. (i) R(B0,K) is inherited by restriction to a union of entire connected components. At each corresponding cut, its high roots are a subset of the full forest's roots. K consecutive bad states in the restricted forest would be bad at their corresponding full prefixes and at all intervening prefixes (its own root count stays unchanged during insertions in deleted components); hence the full forest would have K consecutive bad states. (ii) for any finite or infinite forest with R(B0,K), the reciprocal sum from any high vertex q onward is <=3K/(q-1). The first good cut at or after q occurs within at most K new labels, unless the forest ends sooner. Each next good cut occurs within K additional labels, and its high root p' is an ancestor of the preceding good root p, so p'-1>=2(p-1). Group into these intervals, including any terminal suffix. Initial contribution <=K/q, subsequent total <=sum_(i>=0) K/[2^i(q-1)] =2K/(q-1). This also holds when the first good cut never occurs because the finite list ends with fewer than K bad states.

## 4. Effective gap and exponent cap (M/C)

Fix B0,K and rational T>1. There exists a computable positive rational delta(B0,K,T) such that every finite forest satisfying R(B0,K) and F<T has T-F>=delta. Use a finite-branching tree of all valid low subsets of primes <=B0, with F<T, and add high vertices in increasing order, using any unused root subset as ordinary children and a smooth multiplier; test exact primality, preserve R(B0,K) and F<T. For prefix gap g=T-F, only generate the next q<=floor(1+6 K T/g). If a finite extension has first new q larger than this, Section 3(ii) gives tail reciprocal sum <g/(2T), so its product differs from prefix by at most T times that sum and its gap stays >g/2. All pruned branches are covered, not ignored. Infinite search tree would contain infinite branch (König). Prefix products along that branch tend to L<=T. If L<T, bounds for the next q are uniformly finite, impossible with increasing integer labels. Thus L=T and the infinite branch obeys R(B0,K); Section 3 forbids rational limit T. Therefore the whole tree is finite. Half its minimum visited gap is the computable delta; no effectivity of Evertse's constant is needed. Optional resource caps in gap_search.py are reported OPEN and never used as certificates. The existence of a terminating unrestricted enumeration is a mathematical consequence, not a runtime guarantee for large B0,K,T.

Apply to original positive exact balance n=2^a 5^e prod(P). F(P)=2/[(1+2^-a)(1+5^-e)], D2 complete union of components, and X>=1, X<=e, Y=floor(log2(5^X)), F(D2)=T_X/(1+2^-a), T_X=5^X/2^Y. If the full forest satisfies R(B0,K), calculate delta0=delta(B0,K,2). Choose L with 6*2^-L<delta0. Then a<L or e<L. In the latter case X<L, and D2 inherits the condition, so compute gaps delta(B0,K,T_x) for all 1<=x<L. Pick A_cap>=L with 2*2^-A_cap<min gaps (empty case L<=1 is immediate). Then a<A_cap for every such exact solution. No extra upper bound on X,e,L(P), individual valuations or number of vertices is assumed. This strictly generalizes the previous K=1 cap and excludes an entire recurrent-branching family. Original H2 still lacks a uniform B0,K, and the remaining multi-component and arbitrarily long bad-frontier intervals are not excluded.

## 5. Executed controls (C)

`audit.py` generated 420 genuine prime forests (including 180 with nontrivial initial singleton components) and 1000 explicitly relaxed integer-label models. These are finite test instances with T chosen as their rational total product, NOT models claimed to be exact H2 or infinite rational prime forests. 1420 window identities, 1244 nonempty windows, 986 windows with new leaves, 1403 explicit positive-error controls, 13440 uniform-tail controls. `verify.py` independently recovers path deficits from normalized endpoint labels, checks nondegeneracy and lcm bounds for all 1420, independently verifies primality and root relations, checks 6687 bounded-return tail inequalities, 873 abstract forests and 40318 restrictions to full components. The abstract cases test the hereditary property, not primality. `gap_cases.py` ran 15 rows, 11 closed and 4 resource-open. The verifier directly enumerates prime labels with an independent sieve (rather than multiplier and child-subset generation), works with a squarefree root product and BFS, agrees exactly on visited node/edge counts, gap and max label of all 11 closed rows. Closed examples for e>=41 via F(P) alone:

| B0 | K | delta(B0,K,2) | a upper bound |
|---:|---:|---:|---:|
| 3 | 2 | 101/741 | 3 |
| 7 | 3 | 157/2717 | 5 |
| 13 | 2 | 5481/824681 | 8 |
| 19 | 2 | 24941/81944941 | 12 |
| 19 | 3 | 1677663/26216077663 | 14 |
| 31 | 2 | 5511/262149511 | 16 |

For e>=41 these follow by exact comparison 2*(2^-a+5^-41+2^-a*5^-41)<delta at the first excluded a and monotonicity. With the earlier X>=21, Y>=48, a>=48 theorem they give exclusion of these structured classes; do not count as disjoint from previous exclusions. Four rows with (B0,K)=(19,4),(31,3),(43,2),(43,3) hit candidate bound 10^7, explicitly OPEN_RESOURCE_LIMIT; no numerical gap inferred. All calculations standard-library exact integers and Fraction. Evertse input is a paper theorem, not verified by these finite tests. Lean/lake absent, no new Lean kernel acceptance or axiom audit. See RUN.sh, SHA256SUMS. No official submission, assignment, lease, beat or note changes.

## 6. Unconditional scope (O)

The result rules out bounded-return rational infinite forests even when they have infinitely many leaves, a new case beyond the previous finite-leaf single-ray theorem. It gives effective finite-solution bounds for each fixed structural pair B0,K. It does NOT prove that all divergent actual solutions have any such pair; a rational infinite forest with at least two persistent infinite components, or with arbitrarily long bad-frontier intervals, remains unexcluded. The number of S-unit terms in Section 2 cannot be sent to infinity using a constant depending on K. No proof-completion percentage asserted. Original H2 unconditional upper bound remains open.
