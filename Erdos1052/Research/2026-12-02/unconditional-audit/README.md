# Erdős 1052 — unconditional-bound audit (2026-12-02 JST)

**Original H2 remains open. No unconditional upper bound has been proved in this run.** No new Lean acceptance, no official submission, assignment, lease, beat or note change. Do not count the previously obtained conditional caps or the negative diagnostic below as progress proving H2. Start-of-run GitHub research-index request returned HTTP 429, so the current shared ledger could not be retrieved. Last confirmed prior index/ledger blobs 9f2b67a992aa5ffe9f874c499fa78db58c0702fc and 712acf203d3d0911fb9752bed7880e770dab355e are not asserted current. Pinned original H2 b4cacd7f1dd8fc29de375938c713eb77fdb3a623, upstream parent bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8. The selected-vertex, local-packet-charge, and two-leaf archives were checked against their included SHA256SUMS (9+7+10 entries). Existing mathematical results are reused, not recounted. No current novelty audit of concurrent research was possible.

## 1. Direct analysis of a hypothetical divergent sequence

Use the actual positive balance with distinct ordinary primes P excluding 2,5,

    (2^a+1)(5^e+1) prod_P(p+1) = 2^(a+1)5^e prod_P p.

Every ordinary prime is supplied exactly once, so the complete two-source forests D2,D5 exist. Write h=v2(p+1), t=v5(p+1), X=v5(2^a+1)+sum_D2 t, Y=sum_D5 h. With F(S)=prod_(p in S)(1+1/p), the exact transfer equations are

    (1+2^(-a)) F(D2) = 5^X/2^Y,
    (1+5^(-e)) F(D5) = 2^(Y+1)/5^X,
    2^Y<5^X<2^(Y+1), X<=e, sum_P h=a.

In particular X,Y are positive and Y=floor(X log2 5). Assume a sequence of original H2 solutions has a_i -> infinity. Pass to a subsequence on which X_i is a fixed positive X or tends to infinity. This dichotomy is exhaustive; no bound on leaf count, local charges, prime size, or any other solution parameter is assumed.

### A. Bounded transfer: a short proof of bounded e (old conclusion, simpler argument)

X fixed implies Y fixed, and |D5|<=Y because every ordinary vertex has h>=1. If e_i -> infinity, take a subsequence on which |D5| is constant and each increasingly ordered prime label is either eventually constant or tends to infinity. The real product F(D5_i) converges to the finite product of the eventually constant factors. This rational has reduced denominator coprime to 5. The exact transfer equation instead makes its limit 2^(Y+1)/5^X, whose reduced denominator is 5^X>1. Contradiction. Thus e is bounded. This independently re-derives the established fixed-X finiteness of the five exponent, without an effective numerical bound or an external theorem. It is NOT a proof of bounded a at fixed e.

Take a further subsequence with e fixed. D5 is then the unique finite complete downward closure of the fixed source (5^e+1)/2. X,Y are fixed, too.

### B. Unbounded transfer: e tends to infinity because X<=e

In this case both a_i,e_i tend to infinity. The exact balance gives F(P_i) -> 2.

### C. Uniform convergence of the finite-support truncations

Here is an elementary loose version of the already established uniform-tail estimate, included to justify the limit argument rather than claim a new bound. Choose one child per internal vertex of each finite forest, giving disjoint upward paths starting at smooth leaves ell=2^h5^t-1. Along a path with first label p, successive labels q satisfy q-1>=2(p-1); its reciprocal sum is <=2/(p-1). At cutoff H=2^m, m>=2, the number of leaves ell<=H is <=(m+1)^2, because 2^h5^t<=2^m+1<2^(m+1). The part of these paths above H thus contributes <=2(m+1)^2/2^m. For larger leaves group ell+1 in (2^k,2^(k+1)], k>=m. There are <=(k+2)^2 possible (h,t) and each complete path contributes <=4/2^k. Consequently

    sum_(p>2^m) 1/p <= [2(m+1)^2 + 8(m+2)^2 + 16(m+2) + 24]/2^m
                       <= 12(m+3)^2/2^m -> 0.

This uniform bound is valid for each source and their union; no primality count for smooth candidates is needed. Log(1+1/p)<=1/p gives uniform convergence of the products. Diagonal extraction fixes membership in D2,D5 for every fixed ordinary prime, yielding disjoint (possibly infinite) limit supports D2*,D5*. For each finite parent all its ordinary children remain in the same source; at most one parent survives for each fixed child. In case A, F(D2*)=5^X/2^Y. This limit support must be infinite: a finite product over odd primes has odd reduced denominator, unlike 5^X/2^Y. In case B, F(D2* union D5*)=2, and that union must be infinite: a finite product equal to 2 would have sum h=1 from its 2-adic valuation, implying exactly one odd prime p and (p+1)/p=2, impossible.

One can also extract simultaneous eventual residues a_i,e_i modulo each fixed positive modulus. All fixed prime source-divisibility and unique-supply tests then persist locally. A fixed vertex whose parent tends to infinity can have no parent in the limit even though it was not an actual source root. Therefore the limit graph must NOT be assumed to have every component attached to a fixed source. The limit conditions are necessary, not sufficient for lifting to exact solutions.

**Unresolved:** exclude all infinite colored prime-support limits arising in A and B with the exact source constraints. The single-ray irrationality result does not imply irrationality of products of several rays. The rational-product limit and source-residue tests alone have not produced a contradiction. A mere larger lower bound, leaf/vertex cap assumed as a hypothesis, or a finite exponent search does not solve this gap.

## 2. Negative diagnostic: exact algebraic balance is not enough after weakening the prime requirements

This section is deliberately a failure analysis, NOT an H2 theorem or counterexample. Two distinct odd-integer-label relaxation families were verified by exact integer arithmetic. A seed chain for a positive incoming integer N removes its exact powers of 2 and 5, then uses the remaining odd 5-free integer p as a label and recursively applies the same process to p+1 until the odd part is 1. Composite labels are permitted in this diagnostic. For the five side with e=142, use the two incoming factors 26 and (5^142+1)/26; for the binary side use 2^a+1. The exact code verifies the seed values below, all label distinctness, local valuation identities and the full integer balance, not merely numerical ratios.

| a | e | X | Y | H2 | H5 | T2 | T5 | source v5 | N2 | N5 |
|---|---|---|---|---|---|---|---|---|---|---|
| 838 | 142 | 109 | 253 | 585 | 253 | 108 | 33 | 1 | 297 | 130 |
| 840 | 142 | 109 | 253 | 587 | 253 | 109 | 33 | 0 | 299 | 130 |

Here H2,H5 in the table mean sums of h in the two forests, NOT the target proposition called H2. Neither seed is a genuine unitary perfect number of the required form, because labels are allowed composite and not required pairwise coprime.

For any current exponent a in these seeds or their descendants, set Q=2^(2a)-2^a+1, and append a new chain of a distinct odd labels

    p_i=1+2^(i+1)(2^a-1), 0<=i<a.

The leaf p_0 has p_0+1=2^(a+1), each later p_i+1=2p_(i-1), and p_(a-1)=Q. Hence its product is exactly 2^(2a)/Q. Also (2^a+1)Q=2^(3a)+1, so replacing a by 3a and appending this chain preserves the bare balance with e unchanged. The new labels are all greater than 2^a+1, hence greater than all earlier labels (including the fixed five-side labels, already less than 2^a at the seed). By induction every stage has distinct odd labels and the exact product identity. This gives unbounded a in the weakened system.

Scope is crucial:

* Starting from 838, the family a=838*3^j,e=142 satisfies every exponent-only filter of the original H2 for the formal variables a,e, but the added chain contains multiples of 5 at i=2 mod 4, so genuine ordinary-label coprimality and the corresponding local 5-adic budget do not persist. It disproves an implication from the bare product identity plus exponent-only congruences and distinct odd labels, **not** from the full forest conditions.
* Starting from 840, 4 divides every a. Thus 2^a=1 mod5 and all added labels are 1 mod5. Genuine local 2,5 valuations and distinct labels coprime to 10 persist, X=109 and Y=253 remain fixed. However v2(a)=3 is explicitly excluded in the original H2, and prime/pairwise-coprime supply is still absent. This disproves a bound from those weaker algebraic forest conditions with that dyadic filter removed, not from H2.
* An exploratory attempt at an allowed high-dyadic seed a=2^20 (with genuine valuations and 5-free labels) did not succeed. No stronger relaxation witness is claimed. No factorization or primality conclusion is taken from that attempt.

The exact identities are proved for all iterations by the telescope; audit.py checks the seeds and three extensions of each family. These are diagnostics of why one cannot silently drop arithmetic hypotheses, not new exclusions of actual solutions. The two families are deliberately not combined to claim an unbounded relaxation satisfying all the stronger hypotheses simultaneously.

## 3. External context and status

Erdős problem 1052 is listed open at https://www.erdosproblems.com/1052 and https://lefttosolve.com/p/Erdos1052.erdos_1052. Hancl and Kolouch, *Erdos' method for determining the irrationality of products*, DOI 10.1017/S0004972711002309, give sufficient fast-growth conditions for irrationality of certain products, not a result covering arbitrary infinite prime forest limits. The recent near-squarefree odd part results (reported 2026-12-01, https://vibemathlab.com/news/erdos-problem-1052-unitary-perfect-cube-case-lean-2026-12) concern smaller repeated exponents, not the e>=41 H2 branch. No external conditional conjecture or unverified theorem is used in the proof above. No new unconditional a-bound, no new actual H2 exclusion, no new Lean theorem. Priority remains a contradiction for ALL divergent exact solution sequences, not another conditional upper bound or lower-bound-only computation. Remote publication was not attempted after the start 429; this report is preserved locally for a non-destructive ledger append.
