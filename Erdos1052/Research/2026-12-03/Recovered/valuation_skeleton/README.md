# Erdős 1052 — valuation truncation, exact cancellation skeletons and the distinguished 3-tree

2026-12-03 JST. Status: M (mathematical proof), C (executed exact arithmetic regressions), P (uncompiled Lean candidates), O (open). **Original H2 remains open.** This study obtains an explicit bound on the dyadic layer from only ONE distinguished source component, with arbitrary internal binary exponents and branching. It also treats the 5-primary part of a source exponent. No remote GitHub operations were attempted.

## 1. Scope and unchanged target

Problem ID `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. The historical official file is `proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.lean`. The historical parent path and blob `bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8`, target blob `b4cacd7f1dd8fc29de375938c713eb77fdb3a623` and integration commit `2e097d213e8b7e4447bcde38f84bdfc2da48dc40` are inherited records; actual source files are not mounted. `target_from_log.txt` is the saved reconstructed display, not an authenticated new upstream read. The previously recorded mathlib manifest revision is `0df444a360eaa60ab8c11dca51a86af692955474` (reported v4.33.1). Three preceding local archives were checked against their manifests (42 entries); see `prior_integrity.txt`. Novelty is relative to accessible material.

Use the established two-source normalization K05/K06:

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P} p.   (E)

Here a,e>0 and P is the finite set of distinct ordinary primes other than 2,5. Every ordinary prime has exactly one supplier, either an actual source or a larger ordinary prime p with that prime dividing p+1. Thus the complete forests D2 and D5 are disjoint. At each node write

    p=2^h 5^t prod(children)-1,       h>=1, t>=0.

All actual labels are odd primes >1; ordinary children are distinct and less than their parent. For a tree A let N=|A|, H=sum h, W=sum t (ordinary nodes only). The total transfer is X=v5(2^a+1)+sum_{D2}t. In particular W<=X in any binary tree. The exact budgets inherited from (E) give Y=floor(log2(5^X)), 1<=X<=e and 2X<=Y<=a. No a cap is assumed. The new arithmetic results in Sections 2–4 need only the finite rooted-tree equation with positive odd labels >1, except that actual source roots require primality and (E).

## 2. M — exact truncation and cancellation skeleton

Fix b=2 or 5, and let the exponent x_v to truncate be h_v if b=2 and t_v if b=5. For a positive integer K evaluate the tree as follows: at every node with x_v>=K replace its entire subtree by the integer -1. At any other node evaluate the same polynomial `2^h*5^t*product(child evaluations)-1`. The resulting integer root value is z_K. Negative intermediate values are allowed; they are not claimed prime.

**Congruence.** z_K == p (mod b^K), where p is the actual root. This follows by induction: a cut vertex has its multiplier divisible by b^K; at an uncut vertex apply compatibility of products with congruence. This does not require any assumption on the number of cut children. Each value is a nonzero odd integer, since -1 is odd and every noncut multiplier is even. In particular a noncut vertex cannot evaluate to -1 because its multiplier and child product are nonzero.

**Magnitude.** Let V_K be the visible (uncut) nodes reachable from the root without going through a cut node. A cut child has absolute value 1. For a noncut vertex the absolute value of the multiplier times its child product is at least 2; subtracting 1 increases the bound by at most a factor 2. Induction gives

    |z_K| <= 2^[sum_{V_K}h + 3 sum_{V_K}t + |V_K|]                 (b=2),
    |z_K| <= 5^[sum_{V_K}t + sum_{V_K}h + |V_K|]                   (b=5).

The second inequality uses 2^h<=5^h and the factor 2<=5. Since |z_K|>=1, |z_K-1|<=2|z_K|. Let S be the sum of all x_v<K (including any nodes hidden below cuts), and set

    C2=3W+N+3,       C5=H+N+3.

Then `|z_K-1|<b^(S+C_b)`. This is also valid if the root is cut. The constants need not be optimized.

**Exact cancellation shape.** If z_K=1, its root is uncut and satisfies

    2^h 5^t prod(child evaluations)=2.

All child values are odd integers, so h=1,t=0, and all child values must be +1 or -1, with an even number of -1 values. Only cut children can evaluate to -1. Inductively every visible node has h=1,t=0, with an even number of immediate cut children. Each terminal visible node has a positive even number of children, all cut: it cannot be an actual leaf, since h=1,t=0 would give actual label 1. Call this a plus-one skeleton. Every visible node has at least one cut descendant, because the tree is finite. Every cut node satisfies x_v>=K. The skeleton is thus an exact necessary condition on a finite tree, not a heuristic near-cancellation.

There is also a useful criterion with unrestricted cuts (not necessarily a common exponent threshold): root +1 is possible iff a path from the root through vertices with h=1,t=0 reaches an internal vertex of positive even child count. Necessity follows by following a visible path to a terminal visible vertex. For sufficiency take the first even-degree vertex on such a path, cut all its children and cut every off-path child of its predecessors. The predecessors have odd degree, so their off-path child counts are even. All path vertices evaluate to +1. An actual leaf with (h,t)=(1,0) is impossible by the >1 assumption. This criterion is used only to exclude the possibility of a threshold skeleton; arbitrary cuts that give +1 need not be realizable by a common threshold.

## 3. M — a uniform valuation bound or a high-exponent skeleton

Put v=v_b(p-1), with p>1, and let L=floor(v/2^N). If L>=C_b, sort all N exponents x_v in nondecreasing order. Start with S=0. At each step let K=S+L. If the next exponent is >=K, stop. Otherwise consume it and add it to S. Every consumption at most doubles K, hence K<=2^N L<=v at every step. All consumed exponents are <K, and all unconsumed ones are >=K. If the list is exhausted, take the final K. In every case S is exactly the sum of exponents <K. Thus

    b^K | (z_K-1),       |z_K-1| < b^(S+C_b) <= b^K,

so z_K=1. Exhaustion is impossible because no cut would then occur and z_K=p>1. Consequently there exists a threshold K>=L with a plus-one skeleton whose cut exponents are all >=L. This proves the dichotomy

    v_b(p-1) < 2^N C_b
    OR such a skeleton exists (indeed with K>=floor(v_b(p-1)/2^N)).  (T)

In particular if the path criterion of Section 2 fails, the valuation is strictly less than 2^N C_b. This is independent of the sizes of the truncated exponents. For b=2 only the opposite total W is used; for b=5 only H is used. The two-primary statement does not require the five-primary one and vice versa.

**A sharper local test.** At any K for which z_K!=1, if b^K divides p-1, the same proof implies that the visible exponent sum plus its opposite-exponent cost and visible vertex count is at least K-1. In the binary case explicitly,

    K <= sum_{V_K}h + 3 sum_{V_K}t + |V_K| + 1.                  (P)

Indeed the nonzero divisible integer has magnitude >=2^K, while the magnitude estimate above bounds it by 2^(visible cost+1). This uses only visible vertices, allowing an arbitrary number of hidden descendants. It is a valid necessary inequality, not an absolute bound by itself.

**Why the skeleton cannot simply be ignored.** For unequal integers m,n>=2 consider odd integer labels q=2^m-1, r=2^n-1 and p=2qr-1. Then v2(p-1)=min(m,n)+1 (expand p-1 and factor the smallest power of 2). The three-vertex pure tree can have arbitrarily large valuation in this relaxed integer model. Its children cut to -1 and its root becomes 1. This does NOT assert that infinitely many such labels are prime or that they are source roots. There are actual finite prime-labelled examples, e.g. 433=2*7*31-1 with v2(432)=4. These certify that even branching is not excluded by local prime-label validity. The independent code checks ten small all-prime examples exactly by trial division. For base 5 the relaxed example q=2*5^m-1, r=2*5^n-1, p=2qr-1 has v5(p-1)=min(m,n), for positive unequal m,n. No relaxed example is a counterexample to H2.

## 4. M — apply the exact source order to ONE distinguished tree, without assuming bounded X

Let a=2^k u with u odd. Suppose k>=2, put B=2^k. Since u is odd, 2^B+1 divides 2^a+1. Also 2^B+1 is odd, is 2 mod 5 (B is divisible by 4), and is 2 mod 3 (B is even). Its ordinary prime factors are all actual binary source roots. At least one such factor r is 2 mod 3, since otherwise their product would be 1 mod 3. Thus 3 | r+1. By unique ordinary supply, there is exactly one such root r and 3 is an immediate child of r. The source factor has no ordinary factor 3 itself. This r belongs to the BASE packet 2^(2^k)+1, even if u has arbitrarily many prime factors.

The order of 2 modulo r is exactly 2B: it divides 2B, does not divide B, and B is a power of 2. Fermat's little theorem yields 2B | r-1 and v2(r-1)>=k+1. Since k>=2, r=1 mod 8 and h_r=1. The child 3 is an actual leaf with h_3=2,t_3=0. For every binary cutoff K>=3 neither r nor 3 is cut. The evaluation at r then has the form `6*m-1` for an integer m (the exact child 3 survives); it cannot equal 1. No matter how many other children, how large their h exponents, or how their subtrees branch, this prevents the high-exponent skeleton from Section 3.

Let N3 be the number of vertices in this unique complete root component and W3=sum t in this component. Applying (T) with C2>=3 gives

    k+1 <= v2(r-1) < 2^N3 (3W3+N3+3).                         (A)

**This bound concerns only the component containing 3, not all of D2, not all leaves, not the number of roots and not X.** It allows every h value below r to be arbitrarily large, including arbitrarily large h at its other children. The anchor is derived from the exact source, not imposed as a new assumption. The local inequality (P) also holds for this component at every 3<=K<=k+1, with the visible set defined solely by thresholding h.

### Uniform a caps in classes, and precise implications for both divergent regimes

If a class of actual solutions has u<=U, N3<=N0 and W3<=W0 whenever 4|a, define C=2^N0(3W0+N0+3). Then every such solution satisfies

    a < U*2^C.                                                   (B)

For k>=2 this is immediate from (A); for k<=1 it follows because C>1. This is a genuine uniform absolute a bound on that class, including arbitrarily many other source components, arbitrary internal binary valuations and unbounded transfer a priori. The proof does not require 8 not dividing e. However the class conditions are NOT established for every H2 solution.

A bounded-X refinement: if X<=X0 and the odd prime factors of u lie in a fixed finite set R, then W3<=X0. With N3<=N0, (A) bounds 2^k by 2^C with C=2^N0(3X0+N0+3), also when k<=1. The earlier persistent-core report (Section 2.1) proved a uniform bound on each fixed odd-prime multiplicity from a fixed dyadic layer and X: for each r in R, starting A0=max(2^C,r), iterate A_(i+1)=A_i*r^[A_i(A_i+1)+2] for X0+1 steps. Its pure-run argument applies to every internal r-power chain; this upper envelope is monotone, and covers b=1 by the report's separate initial-step convention. Thus one can use a<=2^C*prod_{r in R} A_(X0+1)(r). This corollary uses that earlier paper theorem, not a newly kernel-verified result. The new contribution is the local bound on the dyadic layer, previously a separate hypothesis.

For an arbitrary hypothetical divergent sequence with k->infinity:

- bounded X: W3 is bounded, so N3 must tend to infinity. In particular the scenario of arbitrarily many components but a uniformly bounded component containing 3 is ruled out, independently of the odd part u and of the rest of the forests;
- X->infinity: (A) forces 2^N3(3W3+N3+3)->infinity, so it is impossible for BOTH of these local quantities to remain bounded. It is not proved which diverges; large W3 remains possible even for bounded N3.

If k is bounded and u->infinity, (A) alone cannot exclude the sequence. The large odd-prime and single huge prime-power obstructions remain. Neither case proves H2 overall. The theorem isolates one mandatory base component and avoids any assumption that a uniformly bounded number of leaves or all components suffice.

## 5. M — separate 5-primary order application (both sources)

For a source B^n+1 with B=2 or 5, suppose 5|n and n=5m. Set x=B^m and Q=(x^5+1)/(x+1)=x^4-x^3+x^2-x+1. This odd positive integer divides the source. It has an ordinary prime factor: Q>=11, and if 5|Q, then x=-1 mod 5 since Q=(x+1)^4 mod 5, and substituting x=-1+5j gives Q=5 mod 25, so v5(Q)=1. (For B=5 it is 1 mod 5.) For every ordinary r|Q, r does not divide x+1, because Q=5 mod r if x=-1 mod r. Now B^n=-1 mod r, hence ord_r(B) divides 2n and does not divide 2m: otherwise x=+1 or -1 mod r, neither of which is compatible with r|Q and r ordinary. Therefore v5(ord_r(B))=v5(n), and v5(r-1)>=v5(n).

Take ANY such root component. If its plus-one skeleton criterion fails (e.g. its root has t>0, or h>1), then the 5-adic version of (T) gives

    v5(n) <= v5(r-1) < 2^N(H+N+3).                               (F)

This controls the 5-part of either actual source exponent using a local binary budget H, without bounding any t. If n/5^v5(n)<=U and there is at least one such component with N<=N0,H<=H0, it gives n<U*5^[2^N0(H0+N0+3)]. For the binary source this is another conditional a cap with no assumed bound on X. It does not control arbitrary odd-prime factors of n, and the existence of a suitable component is unproved in general. For a large 5-part without this condition, the quantitative skeleton alternative remains. This does not assert the dyadic anchor 3 lies in the top 5-quotient.

## 6. C — actual executed regressions, P — formalization scope

The two programs are independent in their central checks: `audit.py` uses nested-tree recursion, sets of possible cut evaluations and the sorted scan. `verify.py` uses flat arrays, exhaustive cut masks and enumeration of candidate prefix thresholds. It independently checks source orders by modular exponentiation. Both use exact integers and standard-library trial division. Small plane rooted tree samples allow composite or repeated ordinary labels, explicitly a relaxed arithmetic domain; this is sufficient to test the arithmetic lemmas, not to assert solutions. All high-valuation controls are deliberate relaxed cancellation examples, not prime solutions. They are not used to establish the universal proof.

Both programs actually ran; the JSON results are byte-identical. Counts in `verification.json` / `independent.json`: 4,895 valid small arithmetic trees, 1,113 random valid trees, 10 deliberate large-valuation cancellation controls, 2,980 exact child-3 cutoff controls, 14 base-source anchor controls and 50 source order controls. Ten actual small prime-labelled cancellation examples are listed; those trees are not asserted to extend to unitary perfect numbers. The theorem follows from Sections 2–5 rather than from extrapolation. `RUN.sh` reproduces both exact outputs and compares them against the saved outputs.

`ValuationSkeletonArithmetic.lean` is a five-declaration auxiliary candidate (scan bound, scan stopping, small multiple, anchor 3, collapsed multiplier). It contains no assumed H2 or new unproved axiom. The graph recursion and source-order integration still need formalization. `environment.log` records the actual absence of Lean/Lake/Elan in this runtime; the pinned parent and checker are not available. The Lean file was not compiled; no official checker or axiom audit executed, new kernel-accepted declarations=0. See `UCRT64.md`. The official one-file proof is NOT supplied because H2 is not established.

## 7. O — next obligations and scope of progress

The newly isolated obstruction for the high-dyadic branch is a single mandatory component (with immediate child 3). To use (A) to eliminate that branch, a uniform bound on its N3,W3 (or a direct bound on its visible threshold costs) would be necessary. No such bound is proved; bounded X supplies W3 only. For unbounded X there is no proof bounding either total transfer or the two local quantities simultaneously. For bounded dyadic layer, arbitrarily large odd parts remain, including unbounded prime labels, even though Section 5 controls one primary part in specified components. The preceding density and cyclotomic-packet charge reductions remain relevant, but do not resolve these issues. No progress percentage increased. No finite congruence families were added as a substitute for a proof.

References: local preceding `erdos1052_persistent_core_20261203.zip` (internal fixed-prime multiplicity bounds and exact forests); `erdos1052_cyclotomic_charge_20261203.zip` (base packets), `erdos1052_gap_growth_20261203.zip` (persistent support limitations). The new proofs here are elementary and do not require an unverified external theorem. For historical comparison, Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317–322, concerns squarefree odd parts, and cannot be substituted for the 5^e hypothesis. Historical parent PR 42923 and source snapshots are not newly accessed or verified. No remote writes, lease/assignment changes, or submission occurred.
