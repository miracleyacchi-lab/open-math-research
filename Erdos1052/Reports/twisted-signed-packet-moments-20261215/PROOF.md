# Twisted cyclotomic moments: two signed low-charge roots across arbitrary exponent powers
2026-12-15 JST. Paper-level partial results with executed integer modular regressions. Not an unconditional bound on a, not a Lean proof or official submission. This extends mixed-sign-pairs-20261204 (one prime 3 mod 4 times an all-1-mod-4 part) to arbitrary multiplicities and numbers of primes in both residue classes. It also supplies elementary mod-25 formulas for all mixed indices and a complementary odd-a formula. Prior signed packet transport, exact ordinary supply, and earlier cyclotomic valuation proofs are credited; no exhaustive novelty claim.

## 1. Setup and moments
Assume the exact single-five balance
(2^a+1)(5^e+1)prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p,
where P consists of distinct odd primes other than 5 and a,e>=1. Every ordinary prime has a unique supplier with multiplicity one. Its complete ordinary descendants are obtained from ordinary factors of p+1. Write p+1=2^h 5^w J where J is the product of immediate ordinary children. Distinct true roots have disjoint complete trees and disjoint child labels.

For an odd d>1 define chi4(k)=1 for k=1 mod4 and -1 for k=3 mod4, and
 A=phi(d),
 B=sum_(k|d) mu(d/k) chi4(k) k
   =chi4(d) prod_(q^j||d) q^(j-1)(q-chi4(q)),
 S_plus=(A+B)/2, S_minus=(A-B)/2,
 E=sum_(k|d,k=3 mod4) mu(d/k).
Multiplicativity of the divisor moments proves the product formula and sum mu(d/k) k=A. In particular S_plus and S_minus are the corresponding parity-restricted first moments. E=0 if any prime of d is 1 mod4, otherwise E=-chi4(d)2^(omega(d)-1), by evaluating sum mu(d/k)chi4(k). Thus E is even if omega(d)>=2.

## 2. Two exact mod-25 signed formulas
Let a=2u, u odd, and d|u, d>1, 5 not dividing d. Define chi8(k)=1 for k=1,7 mod8, -1 otherwise, and
 N(k)=2^k-chi8(k)2^((k+1)/2)+1,
 T(k)=2^k+chi8(k)2^((k+1)/2)+1.
They are coprime positive odd integers, product 4^k+1; N(k) is a 5-unit and v5(T(k))=1+v5(k)=1 for the indices here. For any odd r, N(k)|N(kr), T(k)|T(kr). Indeed in the quotient by A_k^s=2^k+s2^((k+1)/2)+1 put U=2^k, V=2^((k+1)/2), so U^2=-1, sV=-(U+1). The factor A_(kr)^(s chi8(r)) reduces to U^r-chi8(r)(U+1)U^((r-1)/2)+1=0, by the four residue classes r mod8. Multiplicativity of chi8 gives the asserted transport. Consequently
 N_d=prod_(k|d)N(k)^mu(d/k), T_d=prod_(k|d)T(k)^mu(d/k)
are coprime positive integer factors of Q_d=Phi_(2d)(4), both 5-free. Indeed the two rational products have disjoint prime supports contained in the coprime N(d),T(d), and their product Q_d is integral.

For k=1 mod4 set y=(-4)^((k-1)/4); for k=3 mod4 set y=-2(-4)^((k-3)/4). Then N(k)=2y^2-2y+1. Binomial expansion modulo25 gives respectively
 N(k)=1-5(k-1)/2,  N(k)=13.
Here and throughout division by units is modular inversion. Since 13=18(1+5/2) mod25 and 18 has order4, product expansion yields
 N_d = 18^E(1-5 S_plus/2) mod25.
In detail, the correction from the first class is -5(S_plus+E)/2, the second contributes +5E/2, so the E terms cancel. For omega(d)>=2,
 Q_d=prod_(k|d)((4^k+1)/5)^mu(d/k)=1-5A/2 mod25.
This follows from (4^k+1)/5=k[1-5(k-1)/2] mod25 and prod k^mu(d/k)=1 (each prime valuation cancels over another prime coordinate). Hence
 T_d = 18^(-E)(1-5 S_minus/2) mod25.
For omega(d)>=2, 18^E is +1 or -1. A sign whose S is not zero mod5 is therefore NOT congruent to either +1 or -1 modulo25.

Every ordinary root p of Q_d has ord_p(2)=4d: smaller odd part of its half-order would force p into an earlier packet as well, contradicting multiplicity one. Thus p=1 mod4 and h=1. If a sign contains only roots with w>=2, its product is +/-1 mod25. Therefore a sign with S nonzero mod5 contains a root w<=1; it is internal because J=1 would give p=1 or9. If 5 divides exactly one of A,B then both signs have such roots; more generally both do when A+B and A-B are both nonzero mod5, and at least one does when A,B are not both zero mod5. This is an all-size result and not a list of tested index primes.

## 3. Absolute residue-class allocation for all powers
Define v_plus=prod_(q^j||u,q=11 mod20)q^j and v_minus=prod_(q^j||u,q=19 mod20)q^j. For each divisor d>1 of EITHER v_plus OR v_minus, every prime is 3 mod4. In the first family A is divisible by5 and B is a unit; in the second A is a unit and B is divisible by5. Thus every mixed-index d in either family has a low-charge internal root in each sign. If d=q^j is a prime power in either family, E=+/-1 gives N_d=2 or3 mod5; Q_d=q mod5 from the geometric quotient with 4^(q^(j-1))=-1 mod5. Since q=+/-1 mod5, T_d also is 2 or3 mod5, so both signs in fact have w=0 roots. This covers arbitrary powers and all d>1 of either family.

A complete tree not containing ordinary 3 contains only labels 1 mod3 (any label 2 mod3 would supply 3 within it). At its true root h=1, so the row gives w even. Selected true-root trees are disjoint, hence among the selected roots at most ONE has w=1, all others w=0. If 3 is five-source-owned no exception is possible. The row and order give 5^w J >=2d+1 for each chosen root. Writing M2 for the product of all immediate ordinary children of all true binary roots, we obtain, whenever v_plus*v_minus>1,
 M2 >= (1/5) prod_(d|v_plus,d>1)(2d+1)^2 prod_(d|v_minus,d>1)(2d+1)^2
    > (1/5) 4^(tau(v_plus)+tau(v_minus)-2) v_plus^tau(v_plus) v_minus^tau(v_minus).
Remove 1/5 if all selected trees avoid 3. The identity prod_(d|v)d=v^(tau(v)/2) proves the second inequality (empty family contributes 1). There are at least 2(tau(v_plus)+tau(v_minus)-2)-1 selected roots with w=0. In particular if u>1 is supported in a single one of these classes, the full-order packet has two distinct internal roots, at least one with w=0 and J>=a+1. If that packet avoids 3 both do. No upper bound on M2, J or a is inferred.

## 4. Higher precision for arbitrary mixed sign supports
Write d=g h, g>1 supported on primes 1 mod4, h>1 on primes 3 mod4, 5 not dividing d. Let l=v5(phi(g)), and define S_plus(h),S_minus(h) using Section 1 at h. Then
 N_d=1-5 phi(g) S_plus(h)/2 mod 5^(l+2),
 T_d=1-5 phi(g) S_minus(h)/2 mod 5^(l+2).
In particular if the corresponding S(h) is a 5-unit the valuation of that sign minus 1 is exactly l+1. This can be much smaller than 1+v5(phi(d)).

Proof in Q_5: lambda=log(-4), v5(lambda)=1 and lambda=-5 mod25. For f=t k with t|h,k|g (so k=1 mod4), use the two analytic expressions for y above. For f=1 mod4, log N(f)=log(2 exp(2z)-2 exp(z)+1) at z=lambda(f-1)/4. Its constant is zero, linear coefficient in f-1 is lambda/2; higher coefficients have v5>=2. Indeed the nth derivative in z at zero is integral by applying y*d/dy to the rational log derivative at y=1 (polynomial denominator equals 1), and lambda^n/n! has valuation >=2 for n>=2. For f=3 mod4, log(N(f)/13)=log((8exp(2z)+4exp(z)+1)/13), z=lambda(f-3)/4. Derivative 20/13 at zero gives linear coefficient 5lambda/13, valuation 2. Higher coefficients have v5>=2 by the same rational derivative argument (denominators powers of 13). Constants cancel when summing over k|g with mu(g/k). Every moment sum mu(g/k)(tk-c)^n is divisible by phi(g) for n>=1: expand and use sum mu=0 and the Jordan products sum mu(g/k)k^m=prod_(q^j||g)q^(m(j-1))(q^m-1), divisible by phi(g) for m>=1. These power series converge because coefficient valuations tend to infinity. Therefore
 log N_d = (lambda/2) phi(g) S_plus(h) mod 5^(l+2).
Both sign products are 1 mod5 because E=0. The inherited cyclotomic logarithm identity (cyclotomic-valuation-20261215, Section 2) gives log Q_d=(lambda/2)phi(d) mod 5^(v5(phi(d))+2). It also follows directly by expanding log((exp(z)-1)/z), whose linear coefficient is 1/2 and whose degree n>=2 coefficients, after substitution lambda*k, have valuation >=n-floor(n/4)-floor(log_5 n)>=2; multiply the Jordan moments. Subtract to get log T_d. Exponentiation preserves the linear term at the indicated precision (l>=0), proving both congruences.

If h is supported wholly on primes 11 mod20 or wholly on primes 19 mod20, then both S(h) are units by Section 3. Thus both signs have some root of w<=l+1, irrespective of the multiplicities or v5(q-1) in h. If l is even and the packet avoids 3, both signs have a root with w<=l+1 and J>=2d+1: either there is a zero-w root or all w positive even. In the latter case the number of roots in that sign is even. A unique minimum w would force v5(sign-1)=w even, contradiction to l+1 odd. Two minimal-w roots have different J congruent mod2d (since 5 is invertible there), so the larger J exceeds 2d. This generalizes the previous mixed-sign theorem with only one prime 3 mod4. No assertion of two such large child products when l is odd and no zero-w root.

## 5. Odd-a complement
For odd a, d>1|a, write Q'_d=Phi_(2d)(2). With the same A,B,E, one has
 Q'_d=18^E[1+5(3A+B)/8] mod25.
Indeed for k=1 mod4, 1+2^k=18[1+5(k+7)/2] mod25; for k=3 mod4 it is -[1+5(k+9)/4]. Their product with Mobius exponents gives the displayed formula, since the constant terms involving E cancel modulo25. If omega(d)>=2 and 3A+B is a 5-unit, Q'_d is not +/-1 mod25, so some root has w<=1. Exact order is 2d as above; root h<=2 (if h>=3, p=7 mod8, 2 is a quadratic residue and its order is odd). Since 3 is supplied by the binary base, every nonbase complete tree avoids 3, so h+w is odd. If w=0 then h=1, J>1; if w=1 then h=2, J=1 would give p=19 of order18, requiring d=9, impossible since 3 cannot divide odd a by unique 3 supply. Thus J>1 and J> d/10. This also applies to every mixed d supported in one of the two classes in Section 3, since exactly one of A,B is a 5-unit. At their prime powers E odd and Q'_d is 2 or3 mod5, giving w=0. This is a new mixed-index local result in the odd-a branch, not an upper bound on a.

## 6. Actual tests and scope
Standard-library Python checker in the current session ran twice with byte-identical output:
{"child_allocation":1221,"exact_packets":754,"lattice":100,"local_values":5000,"mixed_double":2873,"mixed_exact_valuations":4687,"mixed_high_precision":2920,"mixed_single":461,"moments":5839,"odd_packets":5839,"prime_power_signs":431,"pure_support":1469,"signed_packets":5839}
PASS: exact modular identities and arithmetic controls only.
SHA256 check.py 1890140b80bec01b05c2c1aaf6e39cc95393a672450b04c9a5439f5421c423af; check.log 4b2860a954db16dab7b5f7de57690c54c3edc35e5cefc260d0910b2252ce97f9. Counts overlap. Small integer packet products and modular evaluation at larger indices are arithmetic controls, not asserted UPNs; the general proofs above do not use finite sampling. No Lean/kernel, official submission, or unconditional bound on a,e,L,K,X. The forced child products may themselves grow. Exact source-blind abundance and mixed-sign pair results were compared, not all archived results re-proved.

Prior research:
- mixed-sign-pairs-20261204, commit 7301ef653bfffb0b0ce75bd5ce46a5281654a9ce (mixed support with one 3-mod-4 prime and pair allocation).
- composite-binary-20261203, commit 129c40166b577a870721cb37f0e8b844b087f7f9.
- signed-binary-low-charge-20261215, c61ab2cc86c7b7a4457427db5f4876d3eb7c97de; full-order-child-totient-stripping-20261215, cfa690618e41ec6a1a5129ba4af4090389e7a656.
- cyclotomic-valuation-20261215, e1d3bd568405b71c0b49146e98923a7dbf545c3d.
- Exact official H2 https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and original https://www.erdosproblems.com/1052 both failed live retrieval this turn; exact archived target read earlier in this conversation. Graham 1989, Subbarao-Warren 1966 (DOI 10.4153/CMB-1966-018-4) are classical background and do not give the required unrestricted single-five finiteness. Immutable separate research entry, no overwrite of shared ledger.
