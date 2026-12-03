# Erdős 1052 — composite binary packet valuations and two signed layer witnesses

2026-12-03 JST. **Original H2 remains OPEN.** Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2` is unchanged. Starting ledger blob `6be910f6f3bbb3893b2637390e5415577a05d40b`; source record `415f59307cc1fdff4b94a752a5bb85cc0a4c4b44`. Previous `binary-child-layers-20261203/README.md` retrieved at blob `6f855b9900c3fdbc2d80c54bd5d71b32d1670368`. The previous ten-entry manifest and ZIP SHA256 `2b53f32fba26dc0368955fedce6bf51174fb0414cb92b7b9fe7105e75c348306` were verified, not rerun or counted as new tests. The preceding exclusion M2<=10^6 for odd e was already recorded in the ledger. No literature-wide priority claim.

## 1. Exact setting

Assume positive integers a,e and distinct ordinary primes P other than 2,5, with

    (2^a+1)(5^e+1) prod_(p in P)(p+1)=2^(a+1)5^e prod_(p in P)p. (E)

Ordinary prime valuations imply unique supply, including multiplicity. The ordinary factors of both sources give complete disjoint descending forests D2,D5. For each ordinary vertex write p+1=2^h 5^w J_p, where J_p is the product of its immediate ordinary children. Define M2 as the product of J_p over all true ordinary roots of the binary source. Direct child products at different true roots have disjoint prime factors. For odd e, 3 is a true five-source leaf, every other ordinary label is 1 mod3, and a=2s with s odd and 5 not dividing s (otherwise 41 from the binary source resupplies3). These facts and the preceding prime-power lemma are inherited, not counted as new.

For d>1 dividing s, define Q_d=Phi_(4d)(2)=prod_(f|d)(4^f+1)^mu(d/f). Q_d is an odd five-unit: every f is odd and 5-free and v5(4^f+1)=1, so the Möbius exponents cancel. Ordinary roots of Q_d are distinct primes and each has exact order4d for 2. Indeed if the odd part of the order were a proper divisor f of d, p would also divide the source 4^f+1, and its smaller cyclotomic packet, contradicting unique supply in 4^s+1. Thus each root has h=1 (p=1 mod4) and

    p=2*5^w*J-1,   2d divides 5^w J-1.                        (R)

In a packet whose complete forest avoids3, J=1 mod3 and p=1 mod3 give w even. Since J odd, J=1 mod6. In such a packet put L_d=lcm(2d,3). Then L_d divides 5^w J-1 (as 5^w=1 mod6). Thus a zero-w root has J>=L_d+1, and two distinct roots with the same w have distinct J congruent modulo L_d, so the larger J>=L_d+1. No bound on w or root counts is assumed.

## 2. M1 — exact fifth-adic valuation for composite support

For ANY odd d with gcd(d,5)=1 and omega(d)>=2,

    v5(Phi_(4d)(2)-1)=1+v5(phi(d)).                          (1)

Proof: work in Q_5. Let lambda=log(-4), which has valuation1 because -4=1-5 and the leading term in the log series is strictly smallest. Exponential and logarithm are inverse on 5 Z_5 and 1+5 Z_5, by their formal identities and convergence. For f odd,

    (4^f+1)/5 = (-lambda/5) f F(f),
    F(z)=(exp(lambda z)-1)/(lambda z)=1+sum_(n>=1)lambda^n z^n/(n+1)!.

The product of f with Möbius exponents is 1 for omega(d)>=2: for each prime q|d its exponent sum cancels over any other prime. Also sum mu(d/f)=0. Therefore Q_d=prod F(f)^mu(d/f), Q_d=1 mod5, and log Q_d=sum mu(d/f) log F(f). Coefficients of log F(z) are lambda/2 in degree1, lambda^2/24 in degree2, and have valuation>=3 in every degree n>=3. For rigor, v5((n+1)!)<=n/4 by the base-5 digit sum formula. A degree n term of (F-1)^j/j has valuation>=3n/4-v5(j)>=(2n+1)/4, since j<=n and v5(j)<=(j-1)/4. This tends to infinity, and is >=3 as an integer for n>=5. Degrees3,4 have the same bound >=3 by direct coefficients: the only possible extra factorial factor5 at degree4 still leaves valuation3, and j<=4 is a five-unit. This proves convergence and the required uniform coefficient estimates without relying on finite tests.

For any integer n>=1 the exact signed moment is

    S_n(d)=sum_(f|d)mu(d/f)f^n=(d/rad(d))^n prod_(q|d)(q^n-1).

In particular S_1=phi(d), and every S_n is divisible by phi(d); S_0=0. Put u=v5(phi(d)). The degree1 term of log Q_d has exact valuation u+1 and every higher term has valuation>=u+2. Therefore v5(log Q_d)=u+1. Since Q_d=1 mod5, the log has the same valuation as Q_d-1. This proves (1), with no transcendence estimates or prime assumptions on d beyond the stated hypotheses.

### Consequence for 3-free packets

If u is even, (1) is odd. If there is a root w=0, choose J>=L_d+1 by (R). Otherwise all w are positive even. The root count is even since Q_d=1 mod5, and Q_d=prod(1-2*5^w J). Its minimal w=m is even and <=u+1, hence <=u. If it were unique, v5(Q_d-1)=m would be even, contradiction. Hence two roots share the minimum, so choose a J>=L_d+1. The selected w is even and <=u. This proves a large internal root in all composite-support packets with even v5(phi(d)).

## 3. M2 — signed second-order refinement

Assume additionally every prime divisor of d is 1 mod4. For any odd f set chi(f)=(-1)^((f^2-1)/8), A_f^eta=2^f+eta*2^((f+1)/2)+1 and N_f=A_f^(-chi(f)). Use the preceding signed transport A_x^eta|A_(kx)^(eta chi(k)) for odd x,k (check k modulo8 using T=2^x,V=2^((x+1)/2), T^2=-1,T+eta V+1=0 modulo A_x^eta). Both signs are odd, coprime, and multiply to 4^f+1. N_f is a five-unit; the other sign contains the factor5. The sign of a root is consistent under divisibility since chi is multiplicative. Under (E), all ordinary roots are squarefree, so N_f contains exactly those true ordinary roots of odd order part g|f belonging to the nonfive sign at g, each once. Consequently

    B_d=prod_(f|d)N_f^mu(d/f)

is an integer divisor of Q_d and the two sign packets B_d and Q_d/B_d have disjoint roots (B_d=1 is allowed for this factorization assertion).

Since all f|d are 1 mod4, t_f=(-4)^((f-1)/4)=exp(lambda(f-1)/4) and N_f=1+2t_f(t_f-1). With z=f-1, expand

    log(1+2 exp(lambda z/4)(exp(lambda z/4)-1))
        = lambda z/2 + lambda^2 z^2/16 + terms of degree>=3,

whose degree n>=3 coefficients have valuation>=3. Indeed the degree n coefficient before taking log is 2(2^n-1)(lambda/4)^n/n!, of valuation >=(3n+1)/4; after j-fold products and division by j the same bound holds, using v5(j)<=(j-1)/4. The series converges on Z_5. Each signed sum of (f-1)^n is divisible by phi(d), by expanding and using the moment formula in section2 including S_0=0. We obtain modulo 5^(u+3):

    log Q_d = lambda phi(d)/2 + lambda^2 S_2(d)/24,
    log B_d = lambda phi(d)/2 + lambda^2(S_2(d)-2phi(d))/16,
    log(Q_d/B_d)= lambda^2(6phi(d)-S_2(d))/48.

In particular v5(B_d-1)=u+1. Write Z_d=(d/rad(d))*prod_(q|d)(q+1)=S_2/phi. If Z_d !=1 mod5 (6=1 mod5), then

    v5(Q_d/B_d-1)=u+2.                                      (2)

Suppose u is odd and all w>0. The full Q_d has even root count and its minimum m<=u+1. If unique then m=u+1 is even. The signed factor Q_d/B_d is 1 mod5 and has even root count. If it contains this unique minimum its valuation of minus1 is m; otherwise every w>=m+2 and its valuation of minus1 is >=m+2. Both contradict (2). Thus either w=0 or repeated minima, and a witness J>=L_d+1 exists, with w even <=u+1. This covers further composite-support divisors, including all d with 2 or 3 distinct prime divisors all 1 mod20 (then Z_d=2^omega(d) mod5). It does NOT assert coverage when u is odd, the signed hypothesis fails, or Z_d=1 mod5.

## 4. M3 — stronger all-divisor and exponent bounds

For odd e, let G(s) consist of:
* every prime-power d>1 dividing s (previous signed layer theorem);
* every d|s with omega(d)>=2 and v5(phi(d)) even;
* every remaining d|s with omega(d)>=2, all prime divisors 1 mod4 and Z_d !=1 mod5.

All chosen witnesses belong to different packets, so their nonempty ordinary child products have disjoint factors. The new inequality is

    M2 >= prod_(d in G(s))(1+lcm(2d,3)).                      (3)

This incorporates the improvement from congruence modulo3 for the old prime-power witnesses as well. In original H2 with odd e, s cannot be 1 or3: a=2,6 each gives X1,Y2,e1 by exact closure. Also 9 cannot divide s since 109 divides 2^18+1 and 109->11->3 would duplicate3. So s has some q!=3,5. The prime-power portion alone gives M2>2^Omega(s)*3^(Omega(s)-v3(s))*s>=6s=3a. Thus **a<M2/3** throughout odd-e H2, independently of M5.

Let r=omega(s), m_q=v_q(s), T_q=m_q(m_q+1)/2, eps_q=v5(q-1) mod2. If all eps_q=0, G contains all d>1. Since prod_(d|s)d=s^(tau(s)/2),

    M2>2^(tau(s)-1)*s^(tau(s)/2),
    a<2*(M2/2^(tau(s)-1))^(2/tau(s)).                        (4)

In general at least 2^(r-1)-1 nonempty squarefree supports have even parity, and all are selected. The number of internal roots is therefore >=2^(r-1)-1. With R_*(K) the maximum count of distinct primes1 mod6 of product<=K, (3) gives r<=1+floor(log2(R_*(M2)+1)).

For r>=2, if at least two eps_q=1, for each fixed q^j select all squarefree subsets of the other primes having parity eps_q. Exactly 2^(r-2) choices; their resulting divisors all selected. Their q-exponent contributions sum at least 2^(r-2) T_q over the distinct d in G. This argument bounds the exponent of each q in prod_(d in G)d, so it does not incorrectly multiply overlapping divisor sets. If exactly one eps_q=1 (q=q0), the same lower bound holds for every q!=q0 using subsets avoiding q0, and T_q0 remains from prime powers. If all primes of s are 1 mod4, the same bound for every q holds even with exactly one odd eps: fix q^j, pair subsets of the other primes by toggling a fixed other prime at exponent1. The residue Z_d is multiplied by q_other+1 modulo5, which is never1; if it is0, both residues are0. At least one of the paired divisors has Z_d!=1, or is a selected prime power. Thus for either >=2 odd eps or all q=1 mod4, r>=2,

    M2 > prod_(q|s) q^[2^(r-2) T_q],
    a < 2*M2^(1/2^(r-2)).                                  (5)

The more precise (3) and (4) can be stronger than (5). In the unique-odd case without the all-1-mod4 hypothesis, keep the q0 term at exponent T_q0; do not claim (5) unconditionally. For a=2s with 5 not dividing s and e even, at most one packet can contain3, so the same theorem on every other packet implies M2 >= prod_(d in G)(1+lcm(2d,3))/(6s+1), since each possible omitted factor is <=6s+1. If the omitted packet is known, use its actual factor instead. If 5 divides s under H2, v5(s)=1 by prior source cap2; layer5 supplies 41 with J=21 and consumes3, so all packets indexed by d|s/5 avoid3 and the product bound for s/5 may be multiplied by21. These extensions use the exact same 3-free local proof. The new a<M2/3 and following double-layer theorem are stated only for odd e.

## 5. M4 — two independent witnesses in many prime-power layers

Let q!=3,5 be an odd prime dividing s, d=q^j, u=v5(q-1), B=N_d/N_(d/q), C=Q_d/B, as in the preceding prime-power report. All roots avoid3 in odd e, so (R) has L_d=6d. The earlier signed lemma gives v5(Q_d-1)=u and, if q=1 mod4, v5(B-1)=u+1. If q=3 mod4, B=2 or3 mod5. Always Q_d=q mod5.

Case (i): q=1 mod4 and q=2 or3 mod5. Then u=0, v5(B-1)=1, C=2 or3 mod5. B must have a zero-w root: otherwise its positive even w force valuation>=2. C must also have a zero-w root, because positive-w roots multiply to +/-1 mod5. Each selected J>=6d+1. Case (ii): q=3 mod4 and q=1 or4 mod5. Both B and C are 2 or3 mod5, so both have zero-w witnesses J>=6d+1. These two cases cover q=11,13,17,19 mod20.

Case (iii): q=1 mod20 (u>=1). Then v5(C-1)=u and v5(B-1)=u+1. In the sign whose valuation is odd, either a zero-w root or repeated even minima gives a witness J>=6d+1. In the other sign some root has even w<=u+1, including w=0 if present. For w>0 set 5^w J-1=6d L, L positive. If w<=u, d=1 mod5^w, so 5^w divides 6L+1. Hence J>=d-(d-1)/5^w>24d/25. If w=u+1, then u odd and d=1 mod5^u. Therefore 5^u divides 6L+1, and 5^u=5 mod6; the positive quotient (6L+1)/5^u is 5 mod6, so it is >=5. Again 6L+1>=5^w and J>24d/25. This second witness is genuinely internal because q>=41 in this case. A zero-w witness of course satisfies the same weak bound. The signs have disjoint prime factors, hence the two selected child products are disjoint. In all three cases the layer contributes more than 5d^2 to M2, since (6d+1)*(24d/25)>5d^2. In cases (i),(ii), the stronger factor (6d+1)^2 applies.

In particular if all prime factors of s are among 1,11,13,17,19 mod20, then

    M2 > 5^Omega(s) prod_(q^m||s) q^[m(m+1)] >= 5^Omega(s) s^2,
    a < 2*sqrt(M2/5^Omega(s)) <= 2*sqrt(M2/5).               (6)

No claim for all other residue classes. More generally multiply (3) by the extra disjoint factor 6d+1 for each prime-power layer of cases (i),(ii), and floor(24d/25)+1 in case (iii); choose the first witness in (3) to be the strong witness from the two-sign proof. These are global bounds in unrestricted exponent size and not another bounded sieve. The constants (6) alone do not bound M2.

## 6. Verification, examples and status

`audit.py`: 613 exact small composite-support cyclotomic products (odd d<=2501, 5-free) computed recursively; 4000 further deterministic modular tests with 2--6 prime factors, multiplicities1--6. Total 4613 checks of (1), 2772 even u, 2221 signed second-coefficient controls, 808 rescued odd-u cases, 215 zero-coefficient cases explicitly NOT forced by the second coefficient. 1200 exact divisor exponent allocations test the combinatorial bounds. `verify.py` independently uses exact rational Möbius products for small d, binomial expansions of normalized sources and recursive multiplicative finite differences for all 4613 inputs, and verifies 160 rational log-series coefficients by derivative recurrence. All shared counts agree. `double_layers.py` independently evaluates normalized prime-power quotients for q<=10000,j<=6 and uses exact least modular inverse J for the congruence; 4590 double-layer controls, 3678 two-zero-charge cases, 912 positive-u signed pairs, 948 minimal-child congruences, 796 optional small-order controls. This tests arithmetic necessities, not actual existence of prime-root packets or full H2 solutions. Reproduce with RUN.sh (exact JSON comparisons and SHA256). No Lean/lake present; no kernel/axiom audit, official submission or assignment changes. The previously completed odd-e M2<=10^6 exclusion is inherited; no new finite range of M2 claimed closed. Unrestricted M2,M5,X,a,e remain open. In particular (3)--(6) cannot by themselves prove an absolute bound without new control of the actual products. Further research should attack that control or combine the two source equations, not simply enlarge a cutoff.

References: [previous signed prime-power layer proof](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/binary-child-layers-20261203/README.md), [shared ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md), [original H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2). The new deductions use exact supply, elementary order and congruence arguments, formal convergent 5-adic series and the proved Möbius moment identity, not a new appeal to an external logarithmic-form theorem.
