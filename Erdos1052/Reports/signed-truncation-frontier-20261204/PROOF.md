# Erdős 1052 — signed truncation frontier, multi-root exception classification, and exact five-source rank budgets

2026-12-04 JST. M: elementary paper proofs. C: executed exact arithmetic regressions. O: original H2 remains OPEN. No assumed upper bound on a,e,X, root count, leaves, depth, or ordinary prime sizes. This work treats genuine composite signed factors with unrestricted root count. It improves the signed-cut norm by charging negative paths only to the actual truncation frontier, and treats the formerly degenerate binary congruence via its first-order expansion.

## 1. Domain and provenance

Use the exact FiveSupport equation
    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1)5^e prod_(p in P)p,
where a,e>=1 and P is a finite set of distinct ordinary primes other than 2,5. Every ordinary prime has exactly one incoming occurrence across sources and ordinary successors. Thus actual ordinary descendant forests are disjoint and each parent label strictly exceeds its children. Write h_p=v2(p+1), w_p=v5(p+1), F(A)=prod_(p in A)(p+1)/p. Each ordinary vertex satisfies p=2^h 5^w prod(children)-1, h>=1,w>=0.

Starting shared ledger blob 5d71d1494b338a94343109a1eb4946ff95d05ee0. Read the recent [successor-cyclotomic-charge](../successor-cyclotomic-charge-20261204/PROOF.md) entry, [order-affine-dispersion](../order-affine-dispersion-20261204/PROOF.md) (fc24a123d01134f8473623c91871e302bcf83c6c), [aggregate-affine](../aggregate-affine-20261204/PROOF.md) (11483b3c730edad534ae9e5ec48d38e15d2c4cc5), [PATH_PLATEAUS](../support-cuts-20261204/PATH_PLATEAUS.md), [MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS](../../Research/2026-12-01/resume/task1/MULTIRAY_BARRIER_AND_ENDPOINT_FINITENESS.md), [EVEN_SUPPLY](../supply-and-anchors-20261204/EVEN_SUPPLY.md) (earlier signed truncation and global 3/2-per-row majorant), [SELF_DISPERSION](../large-target-balance-20261204/SELF_DISPERSION.md) (6af288ae3bf0687a245e8b4eb93591685e5a0a67), [MASS_CUTS](../large-target-balance-20261204/MASS_CUTS.md) (b95236830d751e816812f2b8ad54c258711e8e6f), and targeted ledger passages on prior signed-half and lattice arguments. This is targeted review, not a complete reproof of the historical archive. Earlier truncation, one-site bounds, and logarithmic-error dispersion results are inherited and not counted as new. The new steps are the visible-frontier norm (with no per-visible-row penalty), the exact treatment of the unit product in a multi-root signed half, and the error-free five-source rank and grouped deficit bounds. No literature-wide novelty claim. Public problem search returned open status at https://www.erdosproblems.com/1052; no new external analytic theorem used. Original H2 target unchanged (../../Research/legacy/phase9/target_H2.txt, b4cacd7f1dd8fc29de375938c713eb77fdb3a623).

## 2. The general signed truncation norm

Take ANY complete finite ordinary forest, with the actual tree equations above. Let A be an antichain of cut vertices (none is a strict ancestor of another), c=|A|. Let U be the union of their complete descendant subtrees, INCLUDING the cut vertices. The visible set V is the complement. Denote sums of h,w over these sets by H_U,W_U,H_V,W_V. The cut set may be empty. Put P0=product of actual ordinary roots.

Replace each cut vertex's entire expression by -1. At every visible vertex evaluate the same exact recurrence z_v=m_v prod(z_child)-1, m_v=2^h_v 5^w_v, with z=-1 on the cuts. The cut-off source root product is R=prod z_root. All evaluated integers are nonzero and odd. If beta=2 and every cut has h>=T, or beta=5 and every cut has w>=T, evaluation commutes with reduction modulo beta^T. Thus
    R = P0 mod beta^T.                                 (1)

The main improved norm is
    **|R| <= 2^(H_V+c) 5^W_V.**                         (2)
Proof: write a_v=|z_v|. Every cut vertex has a_v=1. By multiplicative cancellation of all visible nonroot child labels,
    |R|=prod_(v in V) m_v * prod_(v in V) a_v/[m_v prod_children a_q].
If z_v>0 the correction factor is a_v/(a_v+1)<1; if z_v<0 it is a_v/(a_v-1)>1. Every negative visible vertex has at least one negative child. Select one such child at each negative visible vertex. Unique parentage implies that the selected edges partition all negative visible vertices into disjoint descending paths terminating at distinct cut vertices. There are at most c such paths. Along a path read upwards from the terminal cut (absolute value 1), the negative magnitudes satisfy a_i>=2a_(i-1)+1>=2^(i+1)-1. The product of the correction factors on a path with l negative visible vertices is at most
    prod_(i=1)^l (2^(i+1)-1)/(2^(i+1)-2) = (2^(l+1)-1)/2^l <2.
Multiply these bounds and discard the factors <1 at positive nodes, proving (2). In particular no cost (3/2)^|V| is needed, even if the uncut depth and branching are unbounded. The proof covers arbitrary cuts, including cuts at true roots when appropriate.

## 3. Binary signed halves: a joint bound on all large-height sites

Now restrict to odd e in original H2. The earlier parity/supply arguments give a=2s, s odd, v5(2^a+1)=1, F(D2)<3/2 (3 is the isolated five-source vertex), and s>=7. Use actual signed factors
    B_s=2^s-chi(s)2^((s+1)/2)+1,
    C_s=2^s+chi(s)2^((s+1)/2)+1,
    chi(s)=(-1)^((s^2-1)/8).
The complete ordinary forests of these two factors are disjoint. For either signed half denote its factor by S, its ordinary root product by P0, and its direct five factor by c0: c0=1 for B and c0=5 for C, so S=c0 P0. Every ordinary root p has 4|p-1 because it divides 2^(2s)+1, hence h_p=1. All ordinary labels exceed 1. Define lambda=log2 5, U_tot=H+lambda W, where H,W are the total ordinary costs of this half (W does not include its direct c0). Exact cancellation gives
    c0 2^U_tot = S F(half) < 2^(s+1).                   (3)
Indeed S/2^s<=145/128 for s>=7, and F(half)<3/2. In particular H<=s; for C the factor c0=5 gives H<=s-2.

Fix any integer T with 2<=T<=(s+1)/2. Cut at any antichain of vertices with h>=T; true roots have h=1 and therefore are never cut. Since S=1 mod 2^T, equation (1) gives c0 R=1 mod 2^T. If c0 R!=1, then
    2^T-1 <= c0 |R| <= c0 2^(H_V+c)5^W_V
            < 2^(s+1-H_U-lambda W_U+c)
by (2),(3). Therefore the new visible-frontier inequality is
    **T+H_U+lambda W_U-c < s+2.**                     (4)
Here -log2(1-2^-T)<1 for T>=2. All high sites may be nested; U counts all actual descendants only once. The integer gap is nonzero automatically on the C side, since 5R cannot equal 1. On the B side it is also nonzero whenever the cut contains at most one vertex in each true-root tree, by the degeneracy theorem below.

In particular take the FIRST high vertex encountered on each downward path from the true roots. This is an antichain of all high vertices having no high strict ancestor. Then U contains EVERY vertex with h>=T, and c is at most their count. Equation (4) yields
    **T+sum_(h_v>=T)(h_v-1) <= s+1**                  (5)
whenever the integer gap is nonzero. This is stronger than a one-site bound and uses no restriction on the ordinary root count.

Order all ordinary heights in the C half, h_1>=h_2>=...>=h_N. For k>=2, h_k<=H/2<=(s+1)/2. If h_k=1 the following bound is trivial; otherwise choose T=h_k in (5). Since at least k heights are >=T,
    (k+1)T<=s+k+1.
Thus **h_k<=1+floor(s/(k+1)) for EVERY 2<=k<=N** on the C side. This is a relative bound in the actual unknown s, not a fixed numerical upper bound on any h or s. The earlier signed-half individual sqrt-loss result for the largest h is separate; this theorem controls all subsequent ranks.

## 4. The formerly degenerate B half: exact shape and first-order obstruction

Suppose now B_s has r>=1 actual ordinary roots, T>=2, and the truncated product R=1. Since all root evaluations are nonzero odd integers of absolute value at least1, every root has absolute value1. A visible vertex cannot evaluate to -1, because m_v prod(z_child) is a nonzero even integer. Consequently each visible root evaluates to +1. Descending from a visible vertex with z=1, the equation m_v prod(z_child)=2 forces m_v=2 and every child's absolute value1, with product positive. Induction shows
    every visible vertex has h=1,w=0,z=1;
    each has an EVEN number of immediate cut children.
Each terminal visible vertex (no visible children) must have at least two cut children: zero children would give its original actual label 2-1=1. Each of the r disjoint nonempty visible trees has a terminal visible vertex. Therefore
    **c is even and c>=2r.**                            (6)
This establishes the stated nondegeneracy of cuts containing at most one cut per root. If c=2r, each visible tree has exactly one terminal vertex, hence is a unary path; all its cut children are exactly the two children at that terminal. This is a complete classification of the minimum-size degenerate frontier, not an assumption that actual forests are unary.

For each cut vertex i put x_i=p_i+1, so x_i is a positive multiple of 2^T. Let l_i>=1 be the number of visible strict ancestors on its path to its true root. Replace the cut value -1 by X_i-1 in a formal integral polynomial. All variables occur in disjoint subtrees, so the polynomial of the root product is multiaffine. Its constant term is1 in this degenerate case. The coefficient of X_i is exactly -2^l_i: at its first visible parent the other child constants have product -1 because the total product of child constants is +1 and the selected cut constant is -1; every remaining visible ancestor multiplies the derivative by2. Other root constants equal1. In fact every nonzero coefficient has alternating sign by subset cardinality, as is seen by substituting Y_i=-X_i, collecting the even number of negative child constants at every visible vertex, and using 2*product-1 with constant term1 and nonnegative remaining coefficients. The first-order identity alone suffices:
    B_s = 1 - J1 mod 2^(2T),   J1=sum_(i in A) 2^l_i (p_i+1).
All terms of degree>=2 disappear at this modulus. Since B_s=1 mod 2^((s+1)/2), put j=min(2T,(s+1)/2). Then
    **2^j divides J1, J1>0.**                          (7)

Let G_i=H(T_i)+lambda W(T_i) be the actual smooth log cost of the entire cut subtree at i. By induction p_i+1<=2^G_i; G_i>=T. All visible vertices have h=1,w=0, hence l_i<=H_V. Consequently
    2^j <= J1 <= 2^H_V sum_i 2^G_i
         <= c 2^(U_tot-(c-1)T) < c 2^(s+1-(c-1)T).
We have proved the new restriction on the degenerate alternative:
    **j+(c-1)T < s+1+log2 c.**                        (8)
Also sum G_i - max G_i < s+1-j+log2 c, by bounding J1 by c 2^(H_V+max G_i). No bound on any G_i or c was assumed.

When B_s is composite, r>=2. In the degenerate case c>=2r>=4, and cT<=H<=s. Thus j=2T, and (8) becomes
    **(c+1)T < s+1+log2 c.**                           (9)
This is an extra T of cost beyond the naive counting bound cT<=s. In particular, for all cuts at T>=(s+1+log2 s)/(2r+1), degeneracy is impossible, since c<=s and c>=2r. Thus (4) holds at those cutoffs, without requiring B_s to be prime or the number of its roots to be bounded.

As a consequence, in the composite B half order all actual heights h_1>=...>=h_N. For 2<=k<=min(N,2r), one has
    **h_k<=1+floor(s/(k+1)).**                         (10)
Indeed T=h_k is in the allowed range when >=2. In the nondegenerate case use (5). In the degenerate case c>=2r>=k and (9) yields (c+1)T<s+1+log2 c<=s+c+1, which implies T<1+s/(c+1)<=1+s/(k+1). This covers at least ranks 2,3,4 for every composite B_s. For k>2r the same bound is not asserted, because many high vertices may be nested below a small frontier. For r=1, j may equal (s+1)/2 instead of 2T; use (8) as written. The composite result treats genuine distinct prime factors and their descendants, not the fictitious successor of their product.

## 5. Exact five-source rank budget and an improved grouped deficit bound (ALL parities)

The general cut norm also gives a useful result without the odd-e restriction. Take the full five-source forest D5. For every e>=1 the source direct dyadic factor is exactly 2, so its ordinary root product is P0=(5^e+1)/2. Let H,W be its total h,w, and X=e-W be the actual binary-to-five transfer, an integer >=1 by the exact balance. Exact source cancellation gives
    2^(H+1)5^W=(5^e+1) F(D5) < 2*5^e,
because the normalized other source contribution is >1.

Let 1<=T<=e and cut at ANY antichain of ordinary vertices with w>=T. Again U includes each cut subtree. Now R=P0 mod 5^T, so 2R=1 mod 5^T; equality 2R=1 is impossible. Equations (1),(2) and the exact total cost imply
    5^T-1 <= 2|R| <= 2^(1+H_V+c)5^W_V.
Multiplying by the hidden cost divided by 2^c yields
    **(5^T-1) 2^(H_U-c)5^W_U < 2*5^e.**              (11)
Every ordinary cut vertex has h>=1, so H_U>=c. Since (5^T-1)>= (4/5)5^T, it follows that
    5^(T+W_U) 2^(H_U-c) < (5/2)5^e.
All quantities T,W_U,H_U,c,e are integers, and therefore
    **T+W_U<=e.**                                     (12)
Moreover equality in (12) forces H_U-c<=1. This exact inequality, with no log(k) error, holds for arbitrary branching, any number of positive sites, and any antichain cut.

In particular use the first vertices with w>=T, so U contains all high-charge sites. If w_1>=...>=w_K>0 are all the positive charges in D5, define W_k=sum_(i<=k)w_i. At T=w_k, (12) proves
    **W_k+w_k<=e, w_k<=floor(e/(k+1)) for 1<=k<=K.**  (13)
Induction gives W_k<=(1-2^-k)e: from W_k+w_k<=e use 2W_k<=e+W_(k-1). This removes the logarithmic error for all ranks in the prior SELF_DISPERSION theorem in the present FiveSupport setting. It includes the earlier exact one-site bound, not a new proof of global finiteness.

An improved deficit estimate follows by ordering the DISTINCT positive charges increasingly u_1<...<u_l, with multiplicities n_i, and S_i=sum_(j<=i)n_j u_j, S_0=0. Taking T=u_i in the first-high cut, W_V<=S_(i-1), so (12) gives
    u_i<=e-W_U=X+W_V<=X+S_(i-1).
Hence X+S_i<=(1+n_i)(X+S_(i-1)). Iterate:
    **e<=X prod_(i=1)^l(1+n_i)<=X 2^K.**             (14)
For K=0 the empty product is1 and e=X exactly. If there are at most l positive charge levels with l>=1, AM-GM gives e<=X(1+K/l)^l. This improves the leading coefficient of the earlier global grouped estimate (H+1)prod(1+n_i). The underlying reason is the cancellation of the hidden dyadic cost H_U-c in (11), not assuming a bound on K or on the number of hidden vertices.

Finally (12) gives further structural information at every cut: the remaining low-charge total W_V must be >=T-X, and if T+W_U=e, the hidden subtrees use at most c+1 dyadic units. In the equality case they consist of the c cut vertices plus at most one additional ordinary vertex, or a single extra dyadic unit at one cut vertex. This is an actual restriction on the hidden topology. It does not assert that equality is attained or exclude all strict-inequality cases.

## 6. Executed verification and limits

Executed audit.mjs twice in the JavaScript runtime after fixing a regression-only empty-forest edge case: the degenerate shape and positive first-order assertion require a nonempty forest, whereas C_3/5=1 has an empty local closure. The universal norm covers the empty forest; the B_s classification explicitly assumes r>=1. Final two outputs agreed. Actual counts: 850 synthetic odd-integer forests, 8650 threshold cuts,600 arbitrary cuts,71282 individual congruences,9265 norm checks (including 15 actual small locally admissible source cuts),5124 negative path checks,254 nonempty degenerate forests/1735 visible shape controls,2504 linear coefficients,254 first-order congruences and 254 linear mass bounds,42404 coefficient-sign checks,4 locally admissible small signed source sides,117172 integer order-statistic controls. Synthetic labels may be composite or repeated, and the small source sides are not asserted full H2 balances.

Executed five_audit.mjs twice; outputs agreed. Complete small five-source closures e=1..23 (3 satisfy the hereditary and individual normalized abundance requirements,20 rejected),7 threshold cuts,1 arbitrary cut,8 integer-gap evaluations,1 nonzero-rank check,3 grouped checks,3 saturation controls,230573 exact integer implication controls. The small eligible sources are e=1,2,4. No new actual H2 solution, no inference from finite test counts. The universal proofs are Sections 2--5. All comparisons in the two retained scripts use exact BigInt or integer arithmetic.

Reproduce:
    node audit.mjs > /tmp/binary.json
    cmp verification.json /tmp/binary.json
    node five_audit.mjs > /tmp/five.json
    cmp five_verification.json /tmp/five.json
Actual executed/readback blobs: audit.mjs 140e50a4a8c721beda2d46cc71c04859a7ab5dc8; verification.json 24ceed4b976f6f2936df98d1b0bb5f7b63974bb7; five_audit.mjs 2b7aae2cd5d60d430ff657947f9ebab3796295f5; five_verification.json 4c9bcc2931a67b366470f5cada3653b78fd7c2bc. Local command-v lean/lake/elan/leanchecker all returned not found; no new Lean kernel verification or axiom audit. No official submission, assignment or old-repository write.

O: No absolute cap on a,e,X, root count or all charges. The new B-side theorem handles the composite case for high sites and classifies its degenerate truncation, but it does not rule out diffuse heights or nested high subtrees at smaller T. The exact five-source ranks still allow increasingly many low charges and unbounded X. All such regimes must be addressed without assuming a uniform bound. Original H2 and Erdős 1052 remain OPEN.
