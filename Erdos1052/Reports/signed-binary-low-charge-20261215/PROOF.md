# Signed binary packets: removing the exceptional prime-power layers

2026-12-15 JST. Paper-level proof of partial structural results; not an unconditional proof of the assigned H2. No Lean or official submission. The earlier cyclotomic-valuation-20261215 handles mixed indices and most prime powers; the following removes its remaining prime-power exceptions using the sign transport from signed-leaf-budget-20261212. This is a targeted archive comparison, not a global priority assertion.

## 1. Setting
Suppose (2^a+1)(5^e+1)prod(p+1)=2^(a+1)5^e prod p, for distinct ordinary odd primes other than 5 and a,e>=1. Ordinary factors have unique supply. Put a=2u with u odd, and for d>1 dividing u put Q_d=Phi_(2d)(4). Each ordinary true root p|Q_d has ord_p(2)=4d, because any smaller order would give a repeated ordinary factor in the earlier packets. Hence p+1=2*5^w J, where J is its ordinary child product; h=v2(p+1)=1. A root with w=0 cannot be a leaf.

## 2. All prime-power indices, without exceptional congruence classes
For odd k define chi(k)=1 for k=1,7 mod8 and -1 otherwise. Write A_k^s=2^k+s*2^((k+1)/2)+1, N(k)=A_k^(-chi(k)), T(k)=A_k^(chi(k)). Then N(k)T(k)=4^k+1 and gcd(N(k),T(k))=1 (odd factors with difference a power of 2). N(k)=1 mod5 for k=1 mod4 and 3 mod5 for k=3 mod4. In particular N(k) is 5-free.

For odd r, A_k^s divides A_(kr)^(s chi(r)): modulo A_k^s put U=2^k,V=2^((k+1)/2), so U^2=-1 and sV=-(U+1). The new factor reduces to U^r-chi(r)(U+1)U^((r-1)/2)+1=0, in each odd residue class mod8. Since chi is multiplicative, N(k)|N(kr) and T(k)|T(kr).

For d=q^j, q an odd prime, m=q^(j-1), B=N(d)/N(m) is an integer >1 dividing Q_d. Indeed for d>=3, N(d)>=2^(d-1)+1 and N(m)<=2^(m+1)+1; d>=3m gives strict inequality except possibly m=1,d=3, where N(3)=13>N(1)=1.

If q=3 mod4, then m,d have opposite residues mod4 and B=2 or 3 mod5. Since positively charged roots are -1 mod5, B must contain a zero-own-charge internal root.

If q=1 mod4, let y_k=chi(k)2^((k-1)/2)=(-4)^((k-1)/4) for k=1 mod4. Both y_d,y_m are 1 mod5. Then N(k)=2y_k^2-2y_k+1 and
N(d)-N(m)=2(y_d-y_m)(y_d+y_m-1),
y_d/y_m=(-4)^(m(q-1)/4).
The second factor y_d+y_m-1 is a 5-adic unit. LTE therefore gives the exact identity
v5(B-1)=1+v5(m(q-1))=1+v5(phi(d))=:v.
If every prime in B had w>v, B would be +/-1 mod5^(v+1), with the positive sign forced by B=1 mod5. This contradicts the exact valuation. Thus some root has w<=v. It is internal: w=0 precludes a leaf, while a leaf with w>0 would be p=2*5^w-1. The order 4d|p-1 gives d|5^w-1. Since d is odd and 4|5^w-1, 4d<=5^w-1. But phi(d) is even, and d>phi(d)>=2*5^(v-1), so 4d>5^v-1. Contradiction.

For mixed indices d (at least two distinct prime factors), the preceding proved normalized cyclotomic identity gives v5(Q_d-1)=1+v5(phi(d)) because Phi_d(1)=1 and Q_d=Phi_d(-4). The same product and leaf-size argument applies. Thus EVERY nonbase binary packet for a=2u has an internal true root with w<=1+v5(phi(d)). The old prime-power exceptions q=4,19 mod25 are removed. In a packet not containing 3 all labels are 1 mod3; thus every root's w is even, so v=1 implies w=0. Own charge is not a bound on descendant charge.

## 3. Two distinct internal roots
For odd d>1 define N_d=prod_(k|d) N(k)^mu(d/k), T_d=prod_(k|d) T(k)^mu(d/k). These are coprime positive integers with product Q_d: sign transport supports their valuations on disjoint prime sets (those of N(d),T(d)), so nonnegativity follows from integrality of Q_d. N_d is 5-free.

At every prime index q>=7, T_q=T(q)/5 is 5-free by LTE and 13 mod16, since T(q)=1 mod16. A leaf root p=2*5^w-1 requires w positive even (odd w gives a multiple of 3), so p=1 mod16. T_q must therefore contain an internal root independent of the root found in N_q. For squarefree d>1 with gcd(d,15)=1, T_d is 5-free and T_d=5^mu(d) mod16, since all nontrivial divisors k are >=7. It likewise contains an internal root. For q^j with q=3 mod4 and q=+/-1 mod5, Q_d=q mod5 and N_d=2 or3 mod5, so T_d=2 or3 mod5 as well. Both signs then contain zero-own-charge internal roots.

## 4. Second 5-adic coefficient
Assume all prime factors of d are 1 mod4. Set P=phi(d), J2=prod_(q^r||d) q^(2(r-1))(q^2-1), l=v5(P), C=Phi_d(1). Every k|d is 1 mod4, and with lambda=log(-4)/4 in 5Z5, y_k=exp((k-1)lambda).
For g(z)=log(2exp(2z)-2exp(z)+1), its first two coefficients are 2 and 1, and the nth coefficient has valuation >=-v5(n!) because (y d/dy)^n log(2y^2-2y+1) at y=1 is integral. Every Mobius sum of (k-1)^n is divisible by P for n>=1, by expansion into Jordan moments. Thus
log N_d = 2 lambda P + lambda^2 (J2-2P) mod5^(l+3).
The normalized expansion of the preceding report, f(z)=log((exp(z)-1)/z), gives
log(Q_d/C) = 2 lambda P + (2/3)lambda^2 J2 mod5^(l+3).
Its first two coefficients are 1/2,1/24; higher coefficient valuations are >=-floor(n/4)-floor(log_5 n), and n-floor(n/4)-floor(log_5 n)>=3 for n>=3. These expansions work also when C=5 by normalization. Subtraction and lambda=-5/4 mod25 give
N_d=1-(5/2)P mod5^(l+2),
T_d/C=1+(25/48)(6P-J2) mod5^(l+3).
In the second congruence, the logarithm starts at valuation l+2, so exponentiating preserves the precision. Consequently v5(N_d-1)=l+1. Section 2's size argument forces a low-own-charge internal root in N_d for all multiplicities.

For mixed d with all prime factors 1 mod4, C=1. If J2/P !=1 mod5, then v5(T_d-1)=l+2. An internal root with w<=l+2 is forced in T_d, since P/5^l is divisible by16, giving 4d>64*5^l>5^(l+2)-1. For instance J2/P=prod_(q^r||d) q^(r-1)(q+1) is 0 mod5 if one prime factor is 4 mod5. If the second coefficient vanishes, no exact higher valuation is asserted.

## 5. Consequences
Let I_nonbase be the number of distinct true internal binary roots in nonbase packets. Let r1 count distinct q|u with q=1 mod4 and q!=5, and r3 count distinct q|u with q=3 mod4 and q!=3. Disjointness and Sections 2-4 give
I_nonbase >= tau(u)-1+(2^r1-1)+r3.
Every packet contributes one; every nonempty squarefree subset of the r1 primes contributes a second, as does each prime counted by r3. The two classes are disjoint.

In particular if all nonbase true roots are leaves, u=1 and a=2. Such a solution cannot have e>=41: the exact dyadic valuation implies at most two ordinary primes, and for e>=2 total abundance <=(5/4)(26/25)(4/3)(8/7)=208/105<2. This closes the exceptional all-leaf subfamily at t=1, not the full H2. No bound on total descendant size or unrestricted a is proved. The ordinary 3 collision for q=5,7 mod8 (q!=5) in the first signed layer is also consistent with these results, but is not claimed new.

## 6. Executed checks and provenance
Standard-library checker in the local bundle ran twice, with identical output: 999 signed-packet identities, 5010 large-index modular prime-power tests, 1024 signed transports, and additional exact coefficient and internal-root congruence checks (8570 counted tests with overlap). Initial prime-list lookup bug corrected before the completed runs. SHA256 check.py b3cb4700e398b3c3539c6c235a381a7e7a0c58fafa7dddb4b3cd0d758f7d3267; check.log dce2ba84075560d85f06c335c5c0671af08eef05a7a1e08fb2a6fd5992661c60. These are algebraic regression checks, not an exhaustive search or evidence of actual new UPNs. The direct live problem pages were inaccessible this turn; exact target recovered from archive. No Lean/kernel check or official submission.

Previous proof: https://github.com/miracleyacchi-lab/open-math-research/blob/e1d3bd568405b71c0b49146e98923a7dbf545c3d/Erdos1052/Reports/cyclotomic-valuation-20261215/PROOF.md
Signed transport: https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/signed-leaf-budget-20261212/PROOF.md
Official target: https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2
Original problem: https://www.erdosproblems.com/1052
