# Superlinear cyclotomic-packet transfer budget, with unrestricted radical rank (2026-12-15 JST)

Paper proof using Matveev's explicit lower bound; exact arithmetic regression checks. Not a solution of Erdős 1052 or assigned H2, not a Lean proof or submission. This extends the earlier weighted-packet-gap and parity-divisor-chain reports by aggregating the abundance budget over arbitrarily many disjoint packets. No fixed radical rank, multiplicities, prime sizes, path complexity, or exponent cutoff.

## 1. Setup and exact disjoint packet telescope

Consider an actual unitary perfect integer n=2^a 5^e prod_{p in P}p, P distinct odd primes outside 5, a,e positive. Thus

    (2^a+1)(5^e+1) prod_{p in P}(p+1) = 2^(a+1) 5^e prod_{p in P}p.

Every ordinary prime has exactly one supplier of multiplicity one (source or parent); ordinary edges decrease in label. The full ordinary forests of the two sources, and of each multiplicative source packet, are therefore disjoint. Put e=b u, b=2^v2(e), u odd. For the assigned H2, b belongs to {1,2,4}. Put T=tau(u), r=omega(u), Y=total v2 row mass of the five-source forest, X=total incoming five charge from the binary source. The exact valuation identities are

    Y=floor(X log_2 5), 2^Y<5^X<2^(Y+1), a>=Y.

For d|u,d>1, define Q_d=Phi_(2d)(5^b), D_d=b phi(d), g_d=Q_d/5^D_d. The factorization 5^e+1=prod_{d|u} Q_d (Q_1=5^b+1) and v2(5^e+1)=v2(5^b+1)=1 show all nonbase Q_d odd. Each is >1 (use the complex root product, modulus of each factor >=5^b-1) and coprime to 5. Thus each supplies a nonempty complete ordinary forest C_d. In actual E these forests are disjoint by unique supply; polynomial coprimality alone would not suffice. Let H_d=sum_C v2(p+1)>=1, W_d=sum_C v5(p+1), F_d=prod_C (1+1/p)>1, j_d=W_d-D_d. Cancellation gives

    Q_d F_d = 2^H_d 5^W_d,
    2^H_d 5^j_d = g_d F_d,                         (1)
    sum_nonbase H_d <= Y,
    prod_nonbase F_d < 2.

In particular for ANY subcollection of the distinct nonbase d,

    sum(F_d-1) < 1.                               (2)

This follows by expanding prod(1+(F_d-1))>=1+sum(F_d-1). The positive source abundance and omitted rows do not enlarge this budget.

## 2. Uniform approximations on two large classes of divisor indices

Write m=d/rad(d), R=rad(d). The exact Möbius formula is

    g_d = prod_{z|R} (1+5^(-b m z))^mu(R/z).

Consequently |ln g_d| <= sum_{z>=1} 5^(-bm z) <= 1/4. Logs in this section and the use of Matveev are natural. In particular 1/2<g_d<2. From (1), 1/2<2^H_d 5^j_d<4, so -H_d<=j_d<=0: j>=1 would give >=10, and -j>=H_d+1 would give <=2^H_d/5^(H_d+1)<1/2.

Choose integer Q=max(2,ceil(log_5 T)). Select two disjoint types of nonbase d:

* A: m>=Q. Set g0=1. Then |ln(g_d/g0)| <= 5^(-bm)/(1-5^(-bm)) <= (5/4)5^(-Q).
* B: d squarefree and every prime dividing d is >=Q. Set eps=mu(d) in {-1,+1}, g0=(1+5^(-b))^eps. Removing the z=1 term leaves only z>=Q. Thus |ln(g_d/g0)| <= sum_{z>=Q}5^(-bz) <= (5/4)5^(-Q).

Write N for the TOTAL number of selected divisors. There is no upper restriction on d or omega(d). The two cases are disjoint since Q>=2.

## 3. Uniform nonzero linear form and accumulation across packets

For selected d define S=2^H_d 5^j_d/g0=F_d(g_d/g0). In type A, S is a nonunit rational since H_d>=1. In type B,

    S=2^(H_d-eps) 5^(j_d+b eps) r_b^(-eps),
    r_b=(5^b+1)/2 in {3,13,313}.

Again S!=1 since r_b>1 and gcd(r_b,10)=1. All exponent absolute values are <=H_d+5. Apply the rational degree-one form of Matveev: for t<=3 positive rational bases, rational product Lambda=prod alpha_i^b_i -1 nonzero and B>=max |b_i|,

    ln|Lambda| > -1.4*30^(t+3)*t^4.5*(1+ln B)*prod A_i,
    A_i>=max(h(alpha_i),|ln alpha_i|,0.16).

Here all nonzero exponent bases are among 2,5,r_b, so A_i may be bounded respectively by 1,2,6. Zero exponents may be omitted; if just one remains, the elementary bound |S-1|>=1/2 suffices. For t<=3 the coefficient is <10^13: 3^4.5<141 and 1.4*30^6*141*12<10^13. Put C=10^13 and B=H_d+5. We obtain

    |S-1| > exp(-C) (H_d+5)^(-C).                (3)

Using |ln(g_d/g0)|<=eta=(5/4)5^(-Q)<=1/20, the elementary mean value estimate |exp(x)-1|<=2|x| for |x|<=eta gives

    |S-1| <= F_d-1 + F_d |g_d/g0-1|
           < F_d-1 + 5*5^(-Q).                 (4)

By Q's definition, 5^(-Q)<=1/T. Summing (3)-(4) over N<=T selected d and using (2),

    exp(-C) sum_selected (H_d+5)^(-C) < 6.       (5)

If N>0, convexity of x^(-C) on x>0 (second derivative C(C+1)x^(-C-2)>0) gives by Jensen

    exp(-C) N (Y/N+5)^(-C) < 6.

Equivalently, the following unconditional all-size lower bound holds:

    Y > N [ exp(-1) (N/6)^(1/C) - 5 ].           (6)

For small N the right side may be negative, so retain prior stronger bounds as appropriate. The exact N is determined by the exponent alone. For a different integer Q>=2 the identical proof replaces 6 by 1+5N*5^(-Q), without requiring Q>=ceil(log_5 T). One can replace C by 2e9 if using only type A, via 1.4*30^5*2^4.5*2<2e9, but the unified bound (6) uses C=10^13 throughout.

## 4. Counting selected indices uniformly over ALL exponent shapes

For each m<Q there are at most 2^r possible rad(d), so the number of divisors with m<Q is <=(Q-1)2^r (including d=1). Hence A has at least max(0,T-(Q-1)2^r) elements. Type B has exactly 2^(r-s)-1 elements, where s=# {p|u:p<Q} <=pi(Q-1). Thus an explicit lower bound for N (when helpful) is

    max(0,T-(Q-1)2^r) + 2^max(0,r-pi(Q-1))-1.   (7)

When T>=2Q 2^r, we have N>=T/2. Otherwise T<2Q 2^r, and the squarefree type B gives

    N >= 2^(r-s)-1 > T/[2Q 2^pi(Q-1)]-1.         (8)

The elementary fact pi(x)=o(x) suffices to show that uniformly over all odd u, for every fixed delta>0, N>=T^(1-delta) for all sufficiently large T. Indeed Q=O(ln T), so 2Q 2^pi(Q-1)=T^o(1). In the first case the same assertion follows from N>=T/2.

For completeness pi(x)=o(x) follows without the prime number theorem. For a fixed product M of the first s primes, pi(x)<=s+(x/M+1)phi(M) by counting complete and partial residue blocks. Thus limsup pi(x)/x<=phi(M)/M. The latter tends to zero: its reciprocal is the convergent-for-each-M sum of 1/n over positive integers with prime factors all dividing M and is at least the harmonic sum through the largest prime factor of M. This proves the stated density limit.

The threshold is effective. For a chosen delta, choose a finite M with phi(M)/M sufficiently small (exact integer comparisons); replace pi(Q-1) in (8) by s+(Q/M+1)phi(M); the resulting denominator is bounded by constant*Q*T^eta with eta<delta, so a computable large T threshold follows by elementary monotonicity. No estimate on primes outside that finite M is needed.

## 5. Superlinear bound in the entire divisor count (new global consequence)

Take delta=1/[4(C+1)]. Then for sufficiently large T, N>=T^(1-delta). Once exp(-1)(N/6)^(1/C)>=10, (6) gives

    Y > (1/(2 exp(1))) 6^(-1/C) N^(1+1/C)
      >= (1/(2 exp(1))) 6^(-1/C) T^(1+3/(4C)).

Absorb the fixed positive constant into T^(1/(4C)) by increasing the effective threshold. Therefore for every actual single-five balance with b in {1,2,4}, with no restriction on radical rank or multiplicities, for all sufficiently large T=tau(u),

    Y >= T^(1+1/(2C)), C=10^13.                  (9)

In particular X>Y/log_2 5 yields

    tau(u) <= (X log_2 5)^(2C/(2C+1))

above that fixed threshold. Equivalently, there exists an effective absolute constant T0 such that for all these balances, tau(u)<=max(T0,(X log_2 5)^(2C/(2C+1))). This is a uniform superlinear cost in the divisor count, including unrestricted radical support. The very small exponent and huge onset threshold make this an asymptotic theorem, not a practical numerical sieve. In the power-dominated case T>=2Q*2^r use the type-A-only bound with C_A=2*10^9, N_A>=T/2. It yields Y>=T^(1+1/(2C_A)) for all sufficiently large T in that case, by absorbing fixed constants.

Comparison: weighted-packet-gap-20261214 bounded individual costs in terms of omega(d) and gave weighted radical sums; parity-divisor-chain-20261215 gives stronger bounds for some low-rank/high-multiplicity configurations. The present theorem uses the GLOBAL excess-product budget (2), Matveev for a common limiting rational core or g0=1, and the two-class counting dichotomy, rather than applying a fixed-rank local bound or a single divisor chain. Selective archive review only; no exhaustive novelty/priority claim.

## 6. Checks, references, and remaining obstruction

check.py tests the exact cyclotomic normalization and rational tail estimates for representative d, full divisor classification and lower counts on small factorizations, nonvanishing of the rational forms, exact known source identities and constants. No finite index/exponent range is used in the theorem. Matveev is an external theorem, not re-proved or kernel checked here. Synthetic checks are not asserted to be actual UPNs.

Sources:
- E. M. Matveev, explicit bound for linear forms in logarithms; stated in Theorem 3 of https://dml.cz/bitstream/handle/10338.dmlcz/148061/MathBohem_145-2020-1_3.pdf and Theorem 2 in https://pmc.ncbi.nlm.nih.gov/articles/PMC7319295/ .
- Erdős problem #1052 https://www.erdosproblems.com/1052 ; original formal statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean .
- Assigned H2 target https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 (archive definition h2-further-proof-20261207/TARGET_H2.txt). Official exact H2 and both R1/R2 child pairs retrieved 2026-12-15; all four children marked open; official target asks for a uniform upper bound on v2(n) and contains 8 not dividing e.
- Prior internal reports weighted-packet-gap-20261214, parity-divisor-chain-20261215, packet-height-radical-20261209, five-frontier-valuation-20261215, nested-prime-alphabet-20261207.

This proves no absolute bound on X,Y,e or a; in particular a prime u has T=2 and is not controlled by the asymptotic theorem. Even with large T the lower bound can be consistent with unbounded X. The fixed-X binary escape and the unbounded-X branch both remain. No official closure, Lean verification, or claim of the original conjecture solved.

Executed regression: both complete Python runs identical; 225 normalization checks, 768 divisor-count checks, 12,153 exact rational selected-tail checks, 11,466 nonzero rational-form checks, constant/exponent arithmetic and two known exact source balances. SHA256 check.py 2fa4ee84379d978df6909e7410c872323eed1fed59f1bc285def6752cbf4ede6; check.log d2babca046866a34a9bfc02615bf3b8c3581b5ff90d719df3b99b1e38655432f.
