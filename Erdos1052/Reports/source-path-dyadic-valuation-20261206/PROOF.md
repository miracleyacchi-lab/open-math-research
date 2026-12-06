# Exact dyadic valuations along source paths

Date: 2026-12-06 JST. Status: mathematical proof and finite exact checks; no new Lean execution. The original H2 and Erdős #1052 remain open.

## 0. Scope and continuity

The starting main commit is `ccd4855cae550cb595ef58a4bf8912323f249b6a`; its Erdős ledger is `1b29600b1b4ceb3cc1ecd59f826fdbc966604f63`. The exact H2 declaration remains the archived declaration `b9ea54b770ec502f2dc5884bfa3e4178546b9985`, from Lean source `b4cacd7f1dd8fc29de375938c713eb77fdb3a623`. In particular it includes both parities of e: `Odd e -> e % 6 = 1` is an implication, and e is at least 41. We do not replace it by an odd-e hypothesis.

This report concerns an actual binary source root and one of its paths. Unlike packet cofactor bounds, the new local inequality does not require an upper bound for the cofactor `(2^a+1)/p` or for a cyclotomic packet divided by p. Its conclusion concerns the **2-part** of the root's order. It does not bound the odd part, a, X, e, the number of leaves, or all source roots.

The proof below first treats positive odd integer paths. Primality is imposed only in the source corollaries. The unique maximizing integer path need not be a prime path. This distinction is essential.

Existing fixed-X five-source finiteness, uniform forest tails, stable source cores, low-leaf order hulls, and single-ray irrationality are used as prior results, not rediscovered here. The newly located Hargrave paper v2 / bundle v6 overlaps several of those directions. See `LITERATURE_AUDIT.md` and `HISTORY_AUDIT.md` for sources, exact hypotheses, and verification boundaries.

## 1. The fixed path data

Fix an odd integer q at least 3, an integer m at least 0, and positive odd integers C_1,...,C_m. Let h_1,...,h_m range independently over the positive integers, and define

    p_0 = q,
    p_i = 2^(h_i) C_i p_(i-1) - 1,   1 <= i <= m.                 (1)

Every p_i is odd, at least 3, and strictly exceeds p_(i-1). The C_i are held fixed when taking a maximum over h. For a genuine ordinary-prime path, numbered from its lower end toward its source root,

    C_i = 5^(w_i) J_i,

where J_i is the product of the other ordinary children of p_i, and w_i=v_5(p_i+1). Complete unique-supply forests give this factorization exactly. The lower end need not be a leaf for the algebraic theorem.

We prove a slightly more general statement. Fix positive odd integers A,B with B<=A and study

    v_2(A p_m - B).

The evaluated integer is positive, since p_m>=3 and B<=A. Thus v_2 is always the valuation of a nonzero integer; no convention for v_2(0) is involved.

## 2. Exact reverse recursion

Initialize A_m=A and B_m=B. For i=m,m-1,...,1 set

    t_i = v_2(A_i+B_i),
    A_(i-1) = A_i C_i,
    B_(i-1) = (A_i+B_i)/2^(t_i).                                (2)

All these operations use finite positive integers. At every stage A_i,B_i are odd and

    1 <= B_i <= A_i.

Indeed t_i>=1, and B_(i-1)<=(A_i+B_i)/2<=A_i<=A_i C_i. Put

    sigma = sum_(i=1)^m t_i,
    r = A_0 q - B_0,
    K = sigma + v_2(r).                                          (3)

The terminal r is positive and even; hence K>=sigma+1. For m=0 the empty sum is zero and r=Aq-B.

### Theorem 1: exact valuation for every exponent vector

If h_i=t_i for every i, then

    v_2(A p_m-B) = K.                                            (4)

Otherwise let j be the largest index with h_j != t_j, so all exponents closer to the upper endpoint agree with (2). Then

    v_2(A p_m-B) = sum_(i=j+1)^m t_i + min(h_j,t_j).               (5)

In particular the exponents below the first mismatch do not affect this valuation.

**Proof.** At one step,

    A_i p_i-B_i = 2^(h_i) A_i C_i p_(i-1) - (A_i+B_i).

The two terms on the right have valuations h_i and t_i. If these valuations differ, the valuation of their difference is their minimum. If h_i=t_i, the expression is exactly

    2^(t_i) [ A_(i-1) p_(i-1)-B_(i-1) ].

Iterate from the top until the first mismatch, or until the terminal expression r. All residual expressions are positive. This proves (4) and (5). QED.

### Corollary 2: unique maximum and complete spectrum

Over all positive integer exponent vectors h, the maximum is exactly K, attained uniquely at h_i=t_i for all i. The set of all possible valuations is

    {1,2,...,sigma} union {K}.                                   (6)

For m=0 the first set is empty.

**Proof.** Every mismatched vector has value at most sigma by (5), while K>=sigma+1. For any ell between 1 and sigma, choose the unique block of successive partial sums from the top containing ell. If its contribution s is below t_j, put h_j=s; if s=t_j, put h_j=t_j+1. Keep all exponents above j critical and take any positive exponents below j. Formula (5) gives ell. QED.

The critical exponents t_i depend on A,B and the fixed C_i, but not on q. The final isolated value K also depends on q. Large gaps between sigma and K are possible; they must not be filled by interpolation.

### Corollary 3: exact test for a valuation threshold

To impose v_2(Ap_m-B)>=L for an integer L>=1, start from the top with remaining threshold L. At step i:

* if L>t_i, one must have h_i=t_i; subtract t_i and continue;
* if 1<=L<=t_i, it is necessary and sufficient to have h_i>=L, with no conditions on lower exponents;
* if all m steps are consumed, the remaining condition is L<=v_2(r).

This is simply (4)-(5) reorganized. It gives exact conditions, without searching arbitrarily large h_i. It is a condition on the valuation only, not a primality test or a source-completion test.

## 3. A uniform bound using only odd path cofactors

### Theorem 4

For all data in Section 1,

    2^[v_2(Ap_m-B)] < 2^m A^(m+1) q product_(i=1)^m C_i^i.       (7)

In particular, for A=B=1,

    2^[v_2(p_m-1)] < 2^m q product_(i=1)^m C_i^i.                (8)

The bound is strict. No primality assumption, bounded h_i, source-product identity, or analytic number-theoretic theorem is needed.

**Proof by induction on m.** For m=0,

    0<Aq-B<Aq,

so 2^[v_2(Aq-B)]<=Aq-B<Aq. For m>=1 let t=v_2(A+B). If h_m!=t, the left side is at most 2^t<=A+B<=2A, whereas the proposed right side is larger than 2A. If h_m=t, put A'=AC_m and B'=(A+B)/2^t. The invariant 1<=B'<=A' holds. The induction hypothesis for the first m-1 steps, multiplied by 2^t<=2A, gives

    2^[v_2(Ap_m-B)]
      < (2A) 2^(m-1) (AC_m)^m q product_(i<m) C_i^i
      = 2^m A^(m+1) q product_(i<=m) C_i^i.

The strict induction inequality remains strict when multiplied. QED.

The same bound follows from the exact recursion: each critical step contributes at most log_2(2A_i), and the terminal valuation is less than log_2(A_0 q). The weights C_i^i correspond to numbering from the lower endpoint. Reversing this numbering without reversing the weights would be incorrect.

## 4. Prime paths: when the algebraic maximum is forbidden

Specialize to A=B=1. Construct the critical path using the unique vector h_i=t_i. If any label of this critical path is composite, then no path with all labels prime can attain K. By the complete spectrum, every such prime path instead satisfies

    v_2(p_m-1) <= sigma.                                        (9)

This is stronger than the generic bound K-1 if v_2(r)>1. If all labels of the critical path are prime, it attains K among local prime paths; this still does not establish that it belongs to a complete source forest or to an exact E solution.

Example: q=7, m=2, C_1=C_2=1 gives t=(1,1), sigma=2, r=6 and K=3. The critical path is

    7, 13, 25.

Thus all prime paths with these fixed odd cofactors have v_2(p_2-1)<=2. There are prime paths, for example 7,13,103 with h=(1,3), whose endpoint has valuation 1. The algebraic maximum 3 is not a prime-path existence statement.

A sharper example occurs inside a known exact E solution. Set q=3 and (C_1,C_2)=(1,5). Then the critical exponents are (1,1), sigma=2, r=12, and K=4. The entire integer-path spectrum is {1,2,4}; valuation 3 never occurs. The critical labels are (3,5,49), with a composite endpoint (and the forbidden ordinary label 5). Therefore every ordinary prime path with these data has endpoint valuation at most 2. The actual path

    3 -> 11 -> 109,   h=(2,1),

attains that bound: v_2(109-1)=2. It lies in the binary source of the known exact solution E(18,4), since 2^18+1=5*13*37*109. Consequently this fixed local shape cannot be a binary source-root path when v_2(a)>=2, by (13). The control solution has e=4 and is outside H2; it illustrates sharpness, not a new H2 witness.

For C_i=1 at every step, the exact values simplify to

    t_i=1, sigma=m, K=m+v_2(q-1),
    p_i^*=1+2^i(q-1).                                          (10)

For q prime, p_s^* is a proper multiple of q at s=ord_q(2). Thus the all-critical path necessarily ceases to be prime by that index. This last modular stopping observation is classical and is not presented as new.

## 5. Application to actual binary source roots

Assume p_m is an ordinary prime dividing 2^a+1, a>=1, and let k=v_2(a). Its multiplicative order satisfies

    ord_(p_m)(2)=2d, d|a, a/d odd,
    v_2(ord_(p_m)(2))=k+1.                                     (11)

Consequently

    k+1 <= v_2(p_m-1).                                         (12)

If k>=2, p_m is 1 modulo 8. The supplementary law for the quadratic character of 2 gives (2/p_m)=1, so ord_(p_m)(2) divides (p_m-1)/2. Hence the stronger necessary condition

    k+2 <= v_2(p_m-1),    k>=2.                                (13)

Equations (12)-(13), combined with the exact recursion, give an exact local valuation filter. For fixed q,C, a target k forces the critical exponent choices from the top as long as the remaining threshold exceeds t_i. A failed critical primality test can replace the upper bound K by sigma. These conditions remain necessary only: satisfying them does not imply p_m|2^a+1, complete unique supply, the other source equation, or H2.

A related small restriction is useful when interpreting escaping edges. Every ordinary binary source root satisfies v_2(p+1)<=2. If a is even, -1 is a square modulo p, so p=1 mod4 and v_2(p+1)=1. If v_2(p+1)>=3, then p=7 mod8, so 2 is a quadratic residue and its order divides the odd number (p-1)/2, contradicting (11). Thus a single unbounded h at the source root itself is impossible. Internal rows are not subject to this same bound.

## 6. Consequence for a low leaf in the fixed-X problem

Recall exact E:

    (2^a+1)(5^e+1) product_(p in P)(p+1)
       = 2^(a+1) 5^e product_(p in P)p,

where a,e>=1 and P is a finite set of distinct primes outside {2,5}. Unique ordinary supply gives the two complete disjoint source forests D_2,D_5. Let

    X = v_5(2^a+1)+sum_(p in D_2) v_5(p+1).

For a genuine path q=p_0,...,p_m ending at a binary source root, write C_i=5^(w_i)J_i as in Section 1. Set J=product_i J_i; J counts immediate ordinary side children along this path, not all their descendants and not other source roots. Then sum_i w_i<=X, so (8) gives

    2^(k+1) < 2^m q 5^(mX) J^m.                               (14)

For k>=2, the left side can be replaced by 2^(k+2). The sharper weighted product from (8) is preferable when the individual C_i are known. For m=0, (12) directly gives 2^(k+1)<=2^[v_2(q-1)]<q; (14) is consistent with the empty-product convention.

If X<=X_0, q<=M, m<=D and J<=J_0, then

    2^(k+1) < 2^D M 5^(D X_0) J_0^D.                           (15)

Thus a family with bounded X and k=v_2(a) tending to infinity cannot simultaneously keep a low leaf, its distance to its source root, and its immediate ordinary side product bounded. By the existing low-leaf order-hull theorem, suitable low leaves lie in a fixed finite set when X is bounded; after a subsequence one can keep q fixed. Therefore a high-dyadic escaping family must have unbounded path length or unbounded J on such paths.

This is a local necessary condition for the **high-dyadic** branch. An unbounded a with bounded v_2(a) is not excluded. In particular, unbounded ord_p(2) does not by itself imply unbounded v_2(ord_p(2)). The low-leaf hull can require an unbounded odd part of the ancestor order while (14) stays bounded on its left. The Dirichlet example in `LOCAL_SOURCE_REVIEW.md` demonstrates this limitation when side forests are left uncontrolled.

Nor do we assert that bounded X bounds m or J. Pure binary leaves spend no 5-charge, and ordinary side branches can carry large labels. These are precisely the costs that the local inequality still leaves available.

## 7. Relation to limiting supplier boundaries

For an escaping sequence of exact E solutions with fixed X, prior five-source finiteness permits a subsequence with e and D_5 fixed. Prior uniform-tail estimates and a diagonal subsequence yield an infinite limiting binary forest D_infinity with

    F(D_infinity)=5^X/2^Y,  Y=floor(X log_2 5).

This compactness and single-chain analysis are prior work, including Hargrave's Proposition 11.1, Theorem 11.2, and the repository's earlier ray reports. They must not be used to identify every limiting component root with an actual source root.

`LIMIT_SUPPLIERS.md` gives the precise additional boundary lemma; its comparison with prior work is in `HISTORY_AUDIT.md`. A fixed vertex outside the stable source core either has an infinite chain of fixed ordinary parents, or its finite chain ends at a limiting root whose actual parent tends to infinity. Actual parents can diverge while the vertex remains fixed. Distinct limiting infinite components can also merge at moving ancestors in finite solutions. The exact 5-charge loss parameter kappa is recorded there; kappa=0 cannot be assumed from real abundance convergence.

The present path theorem applies to the entire actual path ending at an actual source root. A path stopped at a limiting component root does not satisfy the source-order premise unless that root is independently known to be a true source root.

## 8. What has, and has not, been proved

Proved here: the exact valuation formula, its full spectrum and unique maximizing integer path; the weighted odd-cofactor upper bound; the prime-path exclusion of an unattainable isolated maximum; the source-order and fixed-X high-dyadic consequences; and the separately documented limiting-supplier/charge boundary.

Retained as prior work: fixed-X five-source finiteness, uniform tails, exact limiting configurations, stable source cores, low-leaf order hulls, and single infinite prime-chain irrationality. The new Hargrave primary source is explicitly integrated rather than treated as absent.

Still unproved: bounds for the odd part of the true ancestor order, all actual path lengths or side products, fixed-X binary escape, unbounded-X escape, the original H2, and general unitary-perfect-number finiteness. No analytic density assumption, finite search cutoff, presumed primality of a critical path, or Lean certification is inserted into these gaps.

The saved checkers verify exact integer formulas and finite source/path controls. Their finite ranges are tests, not universal proofs. The universal statements are established in Sections 2-6.

## References

1. S. W. Graham, *Unitary Perfect Numbers with Squarefree Odd Part*, Fibonacci Quarterly 27 (1989), 317-322. <https://www.fq.math.ca/Scanned/27-4/graham.pdf>. Chain growth and the squarefree-odd-part classification; not arbitrary repeated 5 exponent.
2. Mason Hargrave, *Unitary perfect numbers with nearly squarefree odd part: Lean-verified results (Erdős Problem 1052)*, paper v2 / bundle v6, record 24734755, published 2026-12-02. <https://doi.org/10.5281/zenodo.24734755>. Relevant: §§4,9,11-12; bundle `proofs/frontier-z3/PROOFS.txt`, `proofs/global/PROOFS.txt`, `proofs/global/iec/PROOFS.txt`, and `ERRATA.md`. Author-reported Lean results have not been independently rebuilt here.
3. Repository, `Reports/low-leaf-order-hull-20261206/PROOF.md`, blob `49a21298152e46df46599c2c61aff25384e79395`; `Reports/stable-source-cores-20261205/PROOF.md`, blob `be7e7f6585e43989c027c27a02ad9328917d2ec1`; `Reports/shared-frontier-ray-gap-20261205/PROOF.md`, blob `79cbb39d346803f074777d37a10275bf7c46b122`.
4. Repository, `Research/2026-12-01/resume/task3/SMOOTH_PRIME_RAY_IRRATIONALITY.md`, blob `a1a10db15bbd25d4c8230ed0fe81f08b15b26b96`; `Research/2026-12-02/Recovered/charged_prefix/README.md`, blob `139bed4737fd5a7913f190cd3b77bc71144889f7`.
5. Repository, `Reports/cyclotomic-core-ceilings-20261206/PROOF.md`, blob `0d0caf72e3b04d0d1e10af5fdd71bd3e05cde04e`, and the bounded-core/weighted-order papers identified in `HISTORY_AUDIT.md`. These give different, often stronger global/packet conclusions under additional cost hypotheses.

No worldwide priority claim is made for the elementary valuation recurrence. The comparison is with the inspected original reports and the stated external sources.
