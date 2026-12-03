# Erdős 1052 — effective selected-packet vertex-count bound (2026-12-02 JST)

M = paper proof using a stated external theorem; C = exact arithmetic regressions; O = open. The original H2 is unchanged and remains open. The shared index (blob 9f2b67a992aa5ffe9f874c499fa78db58c0702fc), ledger (712acf203d3d0911fb9752bed7880e770dab355e), and pinned original parent Lean source (bccf3981f67c43ba1b5d442c23f4a4fcf362e6b8) were successfully retrieved. The subsequent retrieval of the old whole-source count report hit HTTP 429; its theorem was available in the ledger. Local prior local_packet_charge_cap and half_unit_cap manifests passed SHA256 verification. No claim of a literature-wide novelty check. Earlier whole-source vertex caps and local charge caps are not counted again.

## 1. Main statement

In the actual exact positive balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,

P comprises distinct ordinary primes (not 2 or 5). Every ordinary prime has exactly one supplier, and the two complete source forests are disjoint. Put a=b*u, b=2^v2(a), u odd. Every binary source factor Q determines a complete forest with H=sum v2(p+1), W=v5(Q)+sum v5(p+1), F=prod(1+1/p). Thus Q F=2^H 5^W and F<2. This follows by cancelling the uniquely supplied ordinary primes in the forest. All children are strictly smaller than the parent. For a positive integer x, write ell(x)=bit_length(x).

**Theorem (M):** Fix K0>=1. Suppose the forest of the base Q=2^b+1 and the forest of every selected maximal odd prime-power packet

    Q=(2^(M*q)+1)/(2^M+1), M=b*q^(j-1), q^j || u,

has at most K0 ordinary vertices. No assumption on W, X, e, the maximum prime factor of u, omega(u), or the structures/charges of any other packet. With E=1024*(K0+1)^2 we have b<2^E and b*q^j<2^E for every such q^j. Consequently a<=2^[E*(2^E+1)]. (Indeed, u divides lcm(1,...,2^E); the product bound on the lcm gives the displayed estimate.) The bound depends on the extra hypothesis K0 and is NOT a proof of H2. The additional hypothesis is different from the preceding bounded-W0 single-leaf theorem, neither is being claimed equivalent to the other. The prior whole-source count theorem imposed a count bound on the entire D2; here only selected packets are restricted.

## 2. Pure prime-power packets: an elementary bound on M and q (M)

Write n=M*q, y=2^-M, K=the actual vertex count of the packet. In this section W=0. Q>1 is odd and 5-free. Therefore K>=1. The identity

    F=(1+y)/(1+y^q)

holds: Q/2^(n-M)=(1+y^q)/(1+y) is in (1/2,1), F>=1 and F<2, and the product is an integral power of 2, necessarily 1. In particular 1<F<1+y. Each p in the packet satisfies 1+1/p<=F, hence p>2^M. Every leaf is 2^h-1 with h>=M+1. No mod-3 or parity condition is needed in this argument.

Partition the vertices into two types by their actual descendant subtrees. A vertex with no branching in its subtree is a leaf or lies over a unique leaf on a pure unary chain. Write its leaf label as 2^h-1 and let B=sum of its unary edge exponents from the leaf (B=0 at the leaf). The recurrence p_next=2^r*p-1, r>=1, gives

    (1-y)*2^(h+B) <= p < 2^(h+B).

Indeed the accumulated intercept from the leaf and the edges is positive and <=2^(B+1)-1, since the suffix powers have distinct exponents in [0,B-1]. Since h>=M+1, the claimed relative error follows. Put A=sum 2^[-(h+B-M)] over these vertices. A is a sum of at most K positive dyadic terms with exponents >=1. All other vertices lie at or above a branch, so p>=2*(2^(M+1)-1)^2-1>2^(2M); their reciprocals are less than y^2.

If A>=1, F>=1+sum_p 1/p>1+y, contradiction. Otherwise repeated binary carrying shows A<=1-2^-K: after carrying equal powers, fewer than or equal to K distinct negative powers of 2 remain (no nonnegative exponent is possible if A<1). Their sum is at most the sum of the first K negative powers. Let delta=2^-K and S=sum_p 1/p. Then

    S <= (1-delta)*y/(1-y)+K*y^2.

Assume y<=delta/[16*(K+2)]. Since y<=1/2, we have S<= (1-delta)*y+(K+2)*y^2 <= (1-15*delta/16)*y <1/2. For nonnegative r_i with sum S<1, prod(1+r_i)<=1/(1-S): multiply 1+r_i<=1/(1-r_i), and prod(1-r_i)>=1-S. It follows that

    F-1 <= S/(1-S) <= S+2*S^2 < (1-delta/2)*y.

But the exact ratio gives F-1=(y-y^q)/(1+y^q)>=y-2*y^3>(1-delta/2)*y, since q>=3 and 2*y^2<delta/2. Contradiction. Thus 2^M<16*(K+2)*2^K, i.e.

    M < K+4+log2(K+2), hence M<=K+4+ell(K+2).

There is also a completely elementary q cap. Every leaf is a signed sum of two powers of 2. Inductively, a pure subtree with k vertices has root label expressible as a sum of at most 2^k signed powers of 2: multiply the children expansions by 2^h and subtract 1; if the total child count is k-1, the number of terms is <=2^(k-1)+1<=2^k. The product of all roots Q is thus a sum of at most 2^K signed powers of 2. A positive integer so expressed has at most 2^K runs of ones in its usual binary representation. To prove this, add all positive terms first, then subtract all negative terms; intermediate integers are nonnegative. Adding or subtracting a single power of two increases the number of runs by at most one, as is seen by the carry or borrow in binary addition. On the other hand, writing x=2^M,

    Q=1+(x-1)*sum_(i=1)^((q-1)/2) x^(2i-1)

has at least (q-1)/2 one-runs (exactly (q-1)/2 for M=1, one more for M>=2). Hence q<=2^(K+1)+1. Together the bounds give n=M*q<2^(2K+4) for K>=1. This proves the pure packet part without Matveev, even for arbitrarily branching forests. The dyadic first-order comparison is essential: treating the empty prefix in the charged-case logarithmic argument as nonzero when W=0 would be invalid.

## 3. Charged prime-power packets: two logarithmic estimates (M)

Assume W>0. Keep n=M*q and actual K; put z=H-(n-M), T=2^z*5^W. Then

    T/F=(1+2^-n)/(1+2^-M), V=T*(1+2^-M), V/F=1+2^-n.

Since Q<2^(n-M) and F<2, both H and W are <=n, and |z|,|z-M|<=n. Also K<=H<=n. Sort the distinct packet primes p1<...<pK. Put F_i=prod_(j<=i)(1+1/p_j), s_i=sum_(j<=i) ell(p_j), F_0=1, s_0=0. Every nonempty increasing prefix is downward closed. Its reduced denominator is the product of its boundary roots, a nonempty product of odd ordinary primes; cancellation removes exactly the nonroot factors by unique supply, and the remaining numerator is a power product of 2 and 5. Hence T/F_i is never 1 for i>=1. For the empty prefix it is also not 1 because W>0. The second target V/F_i is strictly >1 for every i, including the empty and full prefixes. This handles all nondegeneracy requirements.

Use the rational case of Matveev's multiplicative logarithmic lower bound (three positive rational factors 2,5, and a rational A; degree1). For a nonzero Lambda=2^r*5^s*A-1, with |r|,|s|<=n+1, set L=2^40*(1+ell(n+2)). If the numerator and denominator of A in reduced form are <=2^J, J>=1, the theorem gives

    |Lambda|>2^(-L*J).

Here the natural logarithmic heights can be bounded by 1,2,J respectively. In the published theorem the coefficient is 1.4*30^(t+3)*t^4.5 with t<=3. The conservative bound follows from 3^4.5<141, ln 2>1/2, and 1+ln(n+2)<=1+ell(n+2). Terms with exponent zero or factor1 can simply be dropped. Source: Theorem 1 of *Multiplicative dependence of k-Fibonacci numbers with the Fibonacci, Lucas, and Pell sequences*, DOI 10.1007/s11139-025-01306-0; also Theorem 2.1, DOI 10.1016/j.jnt.2020.05.005. These two published real multiplicative versions were located; their theorem statement, not an unverified numerical approximation, is used. No formalization of Matveev is claimed.

For A=1/F_i we can take J=1+s_i, since p+1<=2^ell(p). For A=(2^M+1)/F_i, take J=M+2+s_i. The latter is the rational factor in V/F_i=2^(z-M)*5^W*A.

For i<K, telescoping the difference of a product from 1, using F/F_i<2, gives

    0<=F/F_i-1<=2*sum_(j>i) 1/p_j<=2*K/p_(i+1).

From T/F-1 and V/F-1 we obtain the upper bounds

    |T/F_i-1| <= 2*2^-M+2*K/p_(i+1),
    0<V/F_i-1 <= 2*2^-n+2*K/p_(i+1).

At i=K omit the tail term. Set d=ell(2*K+2)+1, D=L+d+3. Comparing lower and upper bounds gives for i<K

    min(M,ell(p_(i+1))-1) < L*(1+s_i)+d,
    ell(p_(i+1))-1 < L*(M+2+s_i)+d,

where ell(p_(i+1))-1<n since p_(i+1)<=Q<2^n. At the terminal prefix,

    M < L*(1+s_K)+d,
    n < L*(M+2+s_K)+d.

Suppose M>D^(K+1). In the first inequality, inducting on i from 1+s_0=1 shows that M exceeds the right side at every intermediate step and thus 1+s_i<=D^i. The terminal inequality contradicts M>D^(K+1). Therefore M<=D^(K+1). The second inequality immediately gives M+2+s_i<=D^i*(M+2), so its terminal version yields

    n < D^(K+1)*(M+2) <= 3*D^(2*K+2).

Since K<=n+1, D<=2^42*(1+ell(n+2)). Let x=log2 n. For n>=2, ell(n+2)<=x+2, so

    x < 2+(2*K+2)*(42+log2(x+3)).

For x>=16, log2(x+3)<=2*sqrt(x) (elementary monotonicity, or differentiate 2*sqrt(x)*ln 2-ln(x+3)). If x>=1024*(K0+1)^2, the right side is at most 2+84*(K0+1)+4*(K0+1)*sqrt(x)<x, contradiction. Hence n<2^E with E as in the theorem. This proof uses arbitrary W, not a bounded-W target list. The first stage controls M as a function of n; the second replaces the M error by the exact n error, avoiding a dependence on M in the conclusion.

## 4. Base component (M)

For Q=2^b+1, put n=b and V=2^(H-n)*5^W=F*(1+2^-n). All prefixes have V/F_i>1; the same single logarithmic estimate as the second stage, now with J=1+s_i (no extra M term), gives n<D^(K+1). Here K<=H<=n+1, W<=n+1 and |H-n|<=n+1 since QF<2^(n+2). Also ell(p)-1<=n for all vertices (p<=Q). The bound on D and same inequality in x show n<2^E; n=1 is immediate. Empty base forest is allowed, including b=2 (Q=5). This step is essentially the earlier whole-source count argument restricted to the base factor and is not a new standalone theorem. Combine with Sections 2–3 and a=b*u to obtain Section 1.

## 5. Exact executed checks (C), status, and residual (O)

Python 3.10+ standard library. `python audit.py > verification.json; python verify.py > independent.json; bash RUN.sh`. Primary: 31 small actual source factorizations/closures, of which 11 satisfy unique ordinary supply and F<2 (43 prefixes); 600 synthetic finite integer forests of varying M,K (no primality assumption in synthetic tests), 414 large-M-gap instances, 496 exact q-block checks, 100 conservative exponent-constant checks. Independent: sieve/BFS reproduces all 31 source rows/43 prefixes; 98,305 addition/borrow binary run checks, 19,447 dyadic multisets, 512 pure-envelope checks and 496 independent cyclotomic block checks. Re-execution both JSON files byte-identical: ALL_SELECTED_VERTEX_CAP_CERTIFICATES_REPRODUCED. The tests check finite arithmetic and the stated intermediate inequalities; the general proof is Sections 2–4, including the external logarithmic theorem, not an extrapolation of the tests. No Lean/lake executable available, zero new kernel-accepted declarations, no axiom audit. No official submission, assignment, lease, beat or note changed.

For any a-divergent sequence of exact H2 solutions, the maximum vertex count among the base and the selected maximal prime-power packets must tend to infinity (otherwise take a bounded-count subsequence). No uniform bound on that count has been proved. In particular this theorem does not rule out simultaneous growth of local charge and selected packet complexity, or bounded-X binary multi-path divergence. It replaces the original target by a different sufficient bound, not an unconditional solution. The earlier 429-related pending research remains preserved in the cumulative Git bundle; the status of this report's publication is recorded separately, not assumed from local creation.
