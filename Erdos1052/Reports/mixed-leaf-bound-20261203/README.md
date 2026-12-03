# Mixed-root quadratic bound, exact dyadic cyclotomic valuation, and forced internal roots

2026-12-03 JST. **Original H2 remains open.** Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2`. M = mathematical deduction, C = executed exact finite controls, O = open. Starting shared ledger blob `9d55578d85f8d912ed111cecf00b07007e9bafcc`. Prior `erdos1052_leaf_order_cap_20261203.zip`: all six SHA256 manifest entries verified and RUN.sh replayed successfully (`ALL_LEAF_ORDER_CAP_CERTIFICATES_REPRODUCED`). The previous results are not counted as new. No literature-wide novelty claim.

## 1. Exact setting

Use positive a,e and distinct ordinary primes P excluding 2,5 with the original exact balance

    (2^a+1)(5^e+1) prod_(p in P)(p+1) = 2^(a+1) 5^e prod_(p in P)p.   (E)

As in the previous reports, unique ordinary prime supply gives complete, disjoint source forests D2 and D5. For every p in P write p+1=2^h_p 5^w_p J_p, with J_p the product of its immediate ordinary children. Use X=v5(2^a+1)+sum_D2 w_p; hence e-X=sum_D5 w_p. Throughout sections 3--7 assume odd e>1 and gcd(e,15)=1, as in the original odd-e H2 branch. Because 3 belongs to the base five-source tree (the singleton 3), no other ordinary vertex can supply 3. All p other than 3 are 1 mod6. M5 is the product of J_p for all nonbase true five-source roots; it is NOT the product of the root labels. Assume M5<=K only when a bound is explicitly conditional on K.

For every odd d>1 dividing e, the nonbase cyclotomic factor C_d=Phi_(2d)(5) is odd, coprime to 5, and greater than 1. Its ordinary prime factors are squarefree and have exact order 2d for 5: a smaller order 2d' with d' a proper divisor of d would supply the same ordinary prime from a different cyclotomic factor. Thus d divides (p-1)/2 for every root of C_d. These roots and all their ordinary child products are disjoint across packets. In particular every prime divisor q of e is 1 mod3, since C_q=(5^q+1)/6 is q mod3 and all its factors are 1 mod3. For a mixed root w>0, p=-1 mod5 implies by quadratic reciprocity that 5 is a square modulo p. Since ord_p(5) is even, p cannot be 3 mod4; consequently h=1. These facts are inherited or rederived, not new results.

## 2. M1: square-root bound for mixed roots

Let p=2J 5^w-1 with J>=1,w>=1 and p>1, and assume p divides 5^d+1. No primality assumption is needed for this particular inequality. Write d=kw+r, 0<=r<w. Since 2J 5^w=1 mod p, multiplication gives 5^r+(2J)^k=0 mod p. The sum is a positive integer, hence at least p. Therefore (2J)^k>=p-5^r>=2J 5^w-1-5^(w-1)>5^w (the last inequality holds for all J,w>=1). Taking real logarithms and k<=d/w gives

    w^2 < d log_5(2J).                                          (1)

In particular a mixed leaf (J=1) satisfies w^2<d log_5 2<d/2. This is an elementary inequality in place of a bound of order d for w; for varying J the bound is O(sqrt(d log(2J))), not O(sqrt d) uniformly in J.

## 3. M2: exact v2 of every odd cyclotomic packet

For every odd integer d>1 (not just divisors of a solution, and not just prime powers),

    v2(Phi_(2d)(5)-1)=1+v2(phi(d)).                              (2)

Proof using convergent power series over Q_2. Put t=v2(phi(d)), k=d/rad(d), R=rad(d). The Mobius product is C_d=prod_(f|d) ((5^f+1)/2)^mu(d/f), because sum mu(d/f)=0. Each normalized factor is 3 mod4, so C_d=1 mod4. Use the 2-adic log on odd units, given by log(1+y)=sum_(n>=1)(-1)^(n-1)y^n/n for y in 2 Z_2. Its multiplicative identity follows from the formal log identity and convergence. On 1+4 Z_2, v2(log u)=v2(u-1) since the first term has strictly smaller valuation than all later terms. Exponential and logarithm are inverse on 4 Z_2 and 1+4 Z_2; this follows from the formal inverse identities, whose series converge there.

Define F(x)=log((1+exp(4x))/2). Write (1+exp(4x))/2=1+T(x), with T(x)=sum_(n>=1) 4^n/(2n!) x^n. The coefficient of x^n has v2>=n since v2(n!)<=n-1. The coefficient of degree n in T^j/j has valuation >=n-v2(j)>=n-floor(log2 n) for 1<=j<=n. Thus F converges for all x in Z_2 and every positive-degree coefficient has valuation at least 1. Formal identity F(x)-F(-x)=4x shows F(x)=2x+sum_(j even>=2)c_j x^j. The series and their evaluation at x in Z_2 agree by absolute 2-adic convergence (both the T series and log expansion converge, and coefficient valuations tend to infinity). Put x0=(log 5)/4, a 2-adic unit. Then log C_d=sum_(f|d) mu(d/f) F(f x0).

For j>=1 the signed moment equals k^j prod_(q|d)(q^j-1). For j=1 it equals phi(d), so the linear term 2 x0 phi(d) has exact valuation t+1. For even j>=2 every q^j-1 is divisible by (q-1)(q+1), so the signed moment has valuation >=t+omega(d)>=t+1. Since c_j has valuation >=1, every even term has valuation >=t+2. This proves v2(log C_d)=t+1, hence (2). The familiar 5-adic counterpart v5(C_d-1)=k follows by reducing the Mobius product modulo 5^(k+1): the lowest exponent f=k has coefficient mu(R)=+/-1 and all other active f are >=3k. We use this counterpart below.

## 4. M3: leaf-only packet restrictions for every odd d

Suppose all roots in C_d have J_p=1. Mixed leaves have h=1 and positive even w because they are 1 mod3, so p=2*5^w-1 and v2(p-1)=3+v2(w) by LTE at 2. (LTE here follows by repeated difference-of-squares factorization.) Pure leaves p=2^h-1 have h an odd prime, h>=3; even order of 5 and p=3 mod4 imply that 5 is a quadratic nonresidue modulo p. Thus h=3 mod4, since h=1 mod4 would give p=1 mod5 and quadratic reciprocity would contradict this. All pure leaves satisfy d|(2^(h-1)-1), so 2^(h-1)>d>phi(d)>=2^t; hence h>=t+2. The count of pure leaves is even, because C_d=1 mod4, each pure leaf is -1 mod4 and each mixed leaf is 1 mod4. Their product is therefore 1 mod 2^(t+2). If there are no mixed leaves this contradicts (2).

If there are no pure leaves, every root is a distinct 2*5^w-1 with even w>0. Their count is even because C_d=1 mod5. Thus C_d=prod(1-2*5^w), and its first nonzero 5-adic term has valuation min w (unique minimum, as labels are distinct). This is even, contradicting v5(C_d-1)=k, which is odd. So a leaf-only packet contains BOTH types of leaves.

Put L_d=lcm(2,ord_d(5)), s_d=v2(ord_d(5)). A pure leaf gives ord_d(2)|h-1 and h-1=2 mod4, so v2(ord_d(2))<=1. Each mixed leaf has w a multiple of L_d by exact root order d|(5^w-1) and even parity. Its p-1 has v2>=3+max(1,s_d). Since the pure product is 1 mod 2^(t+2), (2) implies t+1>=3+max(1,s_d). Finally (1) gives L_d^2<=w^2<d log_5 2. Thus necessary conditions for a leaf-only packet are

    v2(ord_d(2))<=1;
    t>=2+max(1,v2(ord_d(5)));
    2 L_d^2<d.                                                   (3)

The last can be strengthened to the exact integer inequality 5^(L_d^2)<2^d. Failure of ANY condition forces at least one internal true root in C_d. This applies to arbitrary composite odd d, with no bound on d, h, w, root count, or forest depth.

## 5. M4: multiplicity budget and finite low-prime certificate

Define r_*(K) as the maximum number of distinct primes congruent to 1 mod6 whose product is at most K. Equivalently take the initial product of the increasing list 7,13,19,31,37,... until it first exceeds K. This is no greater than the old r(K) using all integers 6i+1. Each internal true root uses at least one distinct ordinary child, so if M5<=K the total count of internal true roots, hence of forced-internal nonbase packets, is <=r_*(K).

For q^m||e set u=v_q(5^(q-1)-1), L=lcm(2,ord_q(5)), a_q=min{a>=1:q^a>2L^2}. By ordinary multiplicative order lifting, lcm(2,ord_(q^j)(5))=L q^max(0,j-u), and the 2-parts of ord_(q^j)(2),ord_(q^j)(5) agree with their values at q. Condition (3) for the q^j packet therefore forces

    a_q <= j <= 2u-a_q.                                         (4)

This equivalence follows by splitting j<=u and j>=u in 2 L^2 q^[2 max(0,j-u)]<q^j. If either of the first two conditions in (3) fails at q, all q-power layers force internal roots. Otherwise put N_q(m)=max(0,min(m,2u-a_q)-a_q+1). In the former case put N_q(m)=0. Each prime-power packet outside the possible interval consumes a different child factor. Consequently

    sum_(q^m||e) (m-N_q(m)) <= r_*(K),
    sum_(q^m||e) max(0,m-2u_q+1) <= r_*(K).                     (5)

In particular m<=r_*(K)+2u_q-1; if q is non-Wieferich to base 5 (u_q=1), every layer j>=2 is forced internal. If all q are non-Wieferich, Omega(e)-omega(e)<=r_*(K). For q=43, v2(q-1)=1, so all layers are forced internal irrespective of Wieferich valuation. With K=50000 the product 7*13*19=1729 is <=K but the next product times31 is 53599>K, so r_*(K)=3 and v_43(e)<=3. This is a much stronger upper bound than the previous m<99 for the same K. No transcendence theorem is used for (1)--(5).

Exact finite census (C): for primes 11<=q<=200000, q=1 mod3, there are 8987 primes; after the first condition in (3), 5243 remain; after the second, 172; after the third, ZERO. Moreover none of these 8987 primes is Wieferich to base5. The two independent enumerations verify the same counts. Thus for these particular primes EVERY q-power packet forces an internal root, even when m is arbitrarily large. For original H2, if all exponent primes are in this finite range, Omega(e)<=r_*(K) and e<=200000^r_*(K). More generally sum of multiplicities of the primes in this range <=r_*(K), without a restriction on other primes. No assertion that all primes outside this range fail the conditions, and no absolute upper bound on the maximum prime q.

## 6. M5: linear transfer bound conditional on M5

Use r=r_*(K), assume odd e>1, gcd(e,15)=1 and M5<=K. Divide the five-side charge e-X into W_leaf (mixed true leaves), W_int (mixed true internal roots), W_below (all nonroot vertices). The base root3 has zero charge. In a given packet C_d all mixed true leaf exponents are distinct multiples of L_d, all <sqrt(alpha d), where alpha=log_5 2<1/2. Their number is <=sqrt(alpha d)/L_d, so their total charge is <=alpha d/L_d. This bound also holds if no mixed leaves exist.

For every d>1 with gcd(d,30)=1, prove d/phi(d)<=L_d/2. Write k=omega(d), order the prime divisors q_i>=2i+5. Then d/phi(d)=prod q_i/(q_i-1)<=prod_(i=1)^k (i+3)/(i+2)=(k+3)/3. Since L_d is even and d|(5^L_d-1), L_d>=4 (L_d=2 would force d|24). For k<=3, (k+3)/3<=2<=L_d/2. For k>=4, L_d>=log_5(d+1)>k log_5 7>6k/5, since 7^5>5^6; also (k+3)/3<=3k/5. This proves the comparison. Thus

    W_leaf(d)<=alpha d/L_d<=alpha phi(d)/2 < phi(d)/4.

Summing over all nonbase divisors d|e and using sum phi(d)=e gives W_leaf<e/4. For each mixed internal root, (1) gives w^2< e log_5(2J_p). There are at most r such roots; by Cauchy--Schwarz and disjoint child products,

    W_int <= sqrt(e A), A=r(r log_5 2+log_5 K).

All nonroot ordinary vertices are descendants of immediate children of true roots and hence <=K, since the labels strictly descend and every initial child divides M5. Base3 has no descendants. Therefore W_below<=sum_(n<=K+1) v5(n)<= (K+1)/4 by the geometric sum of floors. This yields

    e-X < e/4 + sqrt(e A) + (K+1)/4.                            (6)

Use sqrt(e A)<=e/4+A, which is (sqrt(e)/2-sqrt(A))^2>=0. The resulting useful linear cap is

    e < 2X+2r(r log_5 2+log_5 K)+(K+1)/2.                      (7)

An integer-only safe cap is e <= 2X+2r(r+bitlength(K))+ceil((K+1)/2). This is conditional on the direct-child product M5<=K; it does not bound X or K absolutely. Its dependence on X improves the old general exponential-in-X cap for fixed K. In particular it is not a proof that e or a is bounded without additional information.

## 7. M6: effective asymptotic transfer estimate

For completeness a sharper estimate as e grows follows from a crude elementary divisor bound. Let ell(d)=bitlength(d). For odd d>1, log(d/phi(d))<= sum_(q|d) 1/(q-1). For q<=ell, bound by sum over all odd integers 3,...,ell of 1/(n-1), at most (1+ln ell)/2. For q>ell use 1/(q-1)<=1/ell and omega(d)<ell, so this remaining sum is less than 1. Hence d/phi(d)<exp(3/2)*sqrt(ell)<6 sqrt(ell). Because L_d>=log_5(d+1), the leaf charge bound alpha d/L_d <= d ln2/ln(d+1) < d/(ell-1) <= 12 phi(d)/sqrt(ell) applies. For d<=e^(1/4), bound W_leaf(d)<=d and sum over all integers in the range to get <=sqrt e. For larger d, ell(d)>(ln e)/(4 ln 2), so sum phi(d) <=e gives

    e-X <= 24 e/sqrt(log_2 e) +(1+sqrt(A))*sqrt e +(K+1)/4.      (8)

Thus for any odd-e sequence with e->infinity and M5 uniformly bounded, X/e->1 (effective elementary argument). This is a restriction on a potential divergent sequence, not a contradiction. The previous BCZ root-core result also controlled certain mixed root products asymptotically; the proof here gives an explicit elementary transfer estimate and (7), not a new assertion of the general BCZ theorem.

## 8. Executed verification and reproducibility

`audit.py`: recursive exact integer cyclotomic factorization d=3,5,...,2001 (1000 cases, 323 prime powers), 80 formal log coefficients using rational derivative recursion, 492000 mixed-root divisibility tests with 1229 hits (composite p allowed in this test of a general divisibility lemma), 8987 prime census, 630 interval controls (synthetic u included and explicitly identified), 99999 odd-divisor ratio controls, 53333 uniform leaf-charge controls. Parameter examples verify actual r_* for K up to 10^50. `verify.py`: independent modular Mobius check for the same 1000 small d and 1000 large factored odd d, direct formal log series to degree24, independent sieve and divisor-enumerated multiplicative orders, modular exponentiation instead of incremental multiplication for mixed-root grid, independently enumerated phi for 499 small d including 265 leaf-charge controls. Both exact implementations agree on all shared census and divisibility results. Initial derivative test implementation used integer zero in an empty sum, causing a float division; fixed by using Fraction(0) before successful rerun. No theorem counterexample was found in the invalid test. The finite controls do not constitute proofs of (2) or the universal bounds; their proofs are sections 2--7. `bash RUN.sh` reproduces both JSONs and checks SHA256. Lean/lake not present; no new Lean acceptance, axiom audit, official submission, or assignment change.

O: M2,M5,X and a remain unbounded by these results. In odd e with bounded M5, arbitrary large prime q with the low-order necessary conditions (3) remains open. Even-e earlier results retained; X33/39/45/51 not newly closed. The finite 200000 certificate is used only for the claimed primes and all their powers, not extrapolated to arbitrary primes. Original H2 not proved.

Sources: [original H2](https://lefttosolve.com/p/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2), [previous leaf-order cap](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/leaf-order-cap-20261203/README.md), [odd root gap](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/Reports/odd-root-gap-20261203/README.md), [shared ledger](https://github.com/miracleyacchi-lab/open-math-research/blob/main/Erdos1052/LEDGER.md). The new proofs use only elementary congruences, quadratic reciprocity, order lifting, convergent 2-adic power series, and ordinary inequalities; no new invocation of Yu, Matveev, or BCZ.
