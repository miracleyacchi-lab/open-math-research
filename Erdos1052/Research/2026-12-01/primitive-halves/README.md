# Erdős 1052 — signed primitive half factors and unconditional root-count bounds

2026-12-01 JST. Research target unchanged: Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2. **Original H2 remains open.** M = mathematical proof; C = exact regression; P = uncompiled Lean candidate; O = open. Start ledger blob a06dfa0447aac0b7880b965ac459ee53a148d35d. Compared manual report blob f3c9b8f4a901c87653bd0a237f196db179bf8c81 and integrated `OddSource.lean` (e4798c06891e5926a5a23b3a6c1777584f67d57a), `AurifeuilleSource.lean` (bbb6f9ff3a2f929335436990bd55d6959ac4d17e) at commit 2e097d213e8b7e4447bcde38f84bdfc2da48dc40. Previous periodic verifier independently rerun against the saved result: all SHA256 checks passed, JSON byte-identical. PR #169273 retrieved open/not merged. Prior K counts unchanged. The method extends established half-product and odd-source lemmas, not claimed to be historically new.

## 1. Odd a: count across all squarefree packets (M)

Assume exact positive unitary-perfect balance (E) with distinct ordinary primes P (excluding 2,5), complete binary forest D2, R2 roots, L2 leaves, X=v5(2^a+1)+sum_D2 v5(p+1). When a is odd, 3 divides its source exactly once; no 5 divides the source, and every ordinary p other than 3 is 1 modulo 3 by unique supply. Also 3 does not divide a, since otherwise 9 divides the source. Each ordinary p !=3 has p+1=2^h 5^t prod children and all children 1 mod 3; thus h+t is odd.

For d|a set Q_d=Phi_(2d)(2)=prod_{f|d}(2^f+1)^mu(d/f). These are integers >1, disjoint prime supports by source squarefreeness. For d=1 Q=3; for d>1 all factors are ordinary, not 3. For squarefree d>1 let k'=omega(d), all divisors f odd. Modulo 8, the factor at f=1 is 3^(+/-1)=3 and all other factors are 1. Modulo 5 all factors are units (3 for f=1 mod4, 4 for f=3 mod4). If any prime factor is 1 mod4, pair divisors with/without it, canceling all factors modulo 5. Otherwise, all primes are 3 mod4 and Q_d=(3/4)^[(-1)^k' * 2^(k'-1)] mod5. Thus Q_d is 3 mod5 for k'=1, 4 mod5 for k'=2, 1 mod5 for k'>=3. Q_d can be a single prime only if h=2, t odd, hence Q_d=-1 mod5. This leaves only squarefree d that are products of two distinct primes 3 mod4; even there a single-root packet costs >=1 in X. (The case of general quotient (2^q+1)/3, q odd >=3 dividing a, already follows from the integrated OddSource arithmetic lemma, no new K claim.)

Let k=omega(a), k3=# prime factors of a congruent to 3 mod4, tau(a)=number of positive divisors. Every divisor packet supplies at least one distinct root; among 2^k-1 nontrivial squarefree packets, at most min(X,binom(k3,2)) can have one root. Hence

    L2 >= R2 >= tau(a)+2^k-1-min(X,binom(k3,2)).      (O1)

The earlier periodic W<=8 hypothesis is unnecessary in the one-prime-divisor case under actual balance. No uniform X or R2 upper bound follows.

## 2. a=2s, s odd: signed primitive factors (M)

For every positive odd d (not assumed squarefree) and epsilon=+/-1 define

    A_d^epsilon = 2^d + epsilon*2^((d+1)/2) + 1,
    chi(m)=(-1)^((m^2-1)/8) for odd m,
    B_d^epsilon = prod_{f|d} (A_f^{epsilon chi(d/f)})^mu(d/f).

The familiar halves A_d^+ A_d^- = 2^(2d)+1 are coprime (difference a power of 2, both odd). If f|g odd and p divides A_f^eta, put x=2^f,y=2^((f+1)/2). Modulo p, x^2=-1 and x+eta*y+1=0. The four cases g/f=1,3,5,7 mod8 show p divides A_g^{eta chi(g/f)} (the same congruence works modulo A_f^eta). The character chi is multiplicative by its mod8 table.

**Integrality, coprimality.** For any odd prime p dividing 2^(2d)+1, ord_p(2)=4f0 with f0|d odd. It first appears at f=f0, in exactly one signed half. For f=f0*j with odd j, LTE gives v_p(2^(2f)+1)=v_p(2^(2f0)+1)+v_p(j). Since signs follow chi and halves are coprime, for fixed epsilon either p never contributes to the selected signed half among f multiples of f0 or always does. Put n=d/f0. In the latter case the exponent of p in the rational product B_d^epsilon equals

    sum_{j|n} mu(n/j) [v_p(2^(2f0)+1)+v_p(j)].

This is the initial valuation if n=1, 1 if n is a positive power of p, and 0 otherwise. Indeed the convolution of mu with the constant function is supported at 1, and v_p(j)=sum_{h>=1} 1_(p^h|j). Thus all valuations are nonnegative and no prime can occur in both signs. Also the two signs multiply to Phi_(4d)(2) by the half-product identity and standard cyclotomic factorization. In particular this proof does not require squarefree d or squarefree source to establish integrality. For p=5, f0=1, initial sign +, initial valuation 1. Hence v5(B_d^epsilon)=1 exactly if d=1 or a positive power of 5 and epsilon=chi(d), zero otherwise.

**Size bound, uniform in d.** For f>=3 odd set u=2^((1-f)/2), so A_f^epsilon/2^f=1+epsilon*u+u^2/2 lies strictly between 1-u and (1-u)^(-1). Inverses obey the same inequalities. At f=1 either normalized factor or its inverse lies in [2/5,5/2]. The product of (1-2^-j) over any finite subset of positive j is strictly greater than 1/4: use the factor 1/2 at j=1, and the product inequality prod(1-x_i)>=1-sum(x_i) for j>=2 with finite sum<1/2. Because sum_{f|d} mu(d/f) f=phi(d), obtain

    2^phi(d)/10 < B_d^epsilon < 10*2^phi(d).

For odd d>=5, phi(d)>=4 (1,2,d-2,d-1 are distinct units), so both integers exceed 1. Exact d=1,3,5 halves are respectively (1,5), (1,13), (5,41), ordered minus then plus.

**Actual balance.** Existing cap v5(2^(2s)+1)<=2 and LTE imply 25 does not divide s. For every d|s with d>=7 the two signed primitive factors exceed 1, are coprime, contain no 5, and divide the actual source; each supplies a distinct ordinary root. Distinct divisor packets cannot share an ordinary prime in actual balance. d=1 supplies no ordinary roots; d=3,5 each supplies one. Thus

    L2 >= R2 >= 2(tau(s)-1)-1_(3|s)-1_(5|s).          (E1)

If e is odd, established a=2s, 5 not dividing s, gives E1 without the last term. In particular for any odd q>=7 dividing s, the quotient (4^q+1)/5 contains the two ordinary factors in d=q: its complete forest has at least two roots, without any bound on W. If q=5 and e odd this exponent is already excluded. For general even e and q=5 the primitive pair is (5,41), so do NOT assert two ordinary roots. E1 improves the direct leaf count per divisor; it does not prove the absolute bound. Pure-power-of-two a outside v2(a)=1 and general even-e branch still need treatment.

## 3. C: reproducible tests

Run python audit.py > verification.json. For all 500 odd d<1000, signed Mobius rational products agree exactly with independent triangular division of signed halves, integer bounds/coprimality and ordinary cyclotomic product identities checked. 1,000 signed factors, 1,000 cyclotomic packets, 4,220 sign-divisibility checks, 403 squarefree congruence cases, 2,046 abstract mod4 residue patterns (k<=10). Two runs JSON byte-identical. These are arithmetic regression tests, not an exhaustive verification of H2. Previous periodic archive SHA256SUMS verified and `python verify.py result.json` reproduced the stored output. No new finite H2 cases claimed closed. 

## 4. P and O

`Erdos1052PrimitiveHalves.lean` is an uncompiled algebraic candidate for the mod8 sign transition and simple parity implication only. No Lean/lake executable found, no new kernel/public axiom audit, no new K count. Full Mobius and valuation proof is paper mathematics. No official submission, beat, note, lease or assignment change. Outstanding: bound R2/L2 or X, or handle an unbounded prime divisor while tau stays fixed. These root lower bounds cannot alone exclude sequences with a single large prime odd part.
