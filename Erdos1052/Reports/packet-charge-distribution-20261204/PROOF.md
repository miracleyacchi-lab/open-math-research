# Erdős 1052 — superlinear total five-source charge over ALL divisor packets

2026-12-04 JST. Status M (paper proof), C (finite exact arithmetic regressions), O (original H2 and original problem still open). No official submission or role/lease changes. The result does not assume polynomial direct-child budgets, bounded radical cardinality, bounded leaves, bounded repeated multiplicities, or either exponent parity. It applies even when 8 divides e.

## 1. Setup and inherited inputs

Let a,e>=1 and P a finite set of distinct primes other than 2,5 satisfying
```
(2^a+1)(5^e+1) prod_{p in P}(p+1)=2^(a+1)5^e prod_{p in P}p.  (E)
```
This is exact for the single repeated odd prime 5 setting of the original H2. See [exact H2](../../Research/legacy/phase9/target_H2.txt), blob b4cacd7f1dd8fc29de375938c713eb77fdb3a623. The original goal is a uniform absolute upper bound on a, not the relative lower bound here.

Write e=b*u, b a power of 2, u odd, t=tau(u), and A_d=Phi_(2bd)(5) for every d|u. Each ordinary prime has exactly one incoming supply of multiplicity one by (E). Ordinary child q|p+1 is strictly smaller than p. Following the unique incoming supplier leads to a source, since the finite parent chain is strictly increasing. Thus the complete ordinary descendant sets S_d of the different A_d are pairwise disjoint; they are also disjoint from the binary source forest. The cancellation identity is
```
F_d=prod_{p in S_d}(1+1/p), c_d=v2(A_d)+sum_{p in S_d}v2(p+1),
h_d=sum_{p in S_d}v5(p+1),
A_d F_d=2^c_d 5^h_d.
```
Indeed ordinary factors on the left of the unnormalized product A_d prod(p+1) are exactly the primes of S_d with exponent one. Define total five-source charge H=sum_{d|u}c_d=1+sum_{p in D5}v2(p+1) <= a+1. This uses v2(5^e+1)=1 and the exact dyadic balance. If X is the binary-source 5-charge, the inherited identity is H=1+floor(X log_2 5). In particular H<=3X+1.

The key joint budget is prod_{d|u}F_d <= prod_{p in P}(1+1/p) <2. Hence
```
sum_{d|u}(F_d-1)<1, and sum log F_d<log 2<1. (1)
```
The first inequality also follows by expanding the product of factors >=1.

Let m=b*d/rad(d), R=rad(d), D=b*phi(d)=m*phi(R), x=5^(-m), eps=(-1)^omega(R), and f_d=A_d/5^D. Möbius inversion yields
```
G_m(R)=prod_{v|R}(1+x^v)^mu(v),
f_d=G_m(R)^eps, T_d=2^c_d/5^z_d=F_d f_d, z_d=D-h_d. (2)
```
This formula, including d=1, follows by writing A_d=prod_{j|d}(5^(bj)+1)^mu(d/j), substituting j=(d/R)v for nonzero Möbius terms, and removing 5^D. Since sum_{v>=1}x^v<=1/4, every such product (and its inverse) lies in [3/4,4/3]; use (1+y)^(-1)>=1-y and prod(1-y)>=1-sum y. Consequently A_d>=3*5^D/4>2, v2(A_d)<=1 and 5 does not divide A_d. It has an ordinary prime, so S_d is nonempty and c_d>=1. Also T_d lies in [3/4,8/3). It follows 0<=z_d<=c_d: z<0 gives T>=10, z>c gives T<3/4. For each fixed positive c there is at most ONE integer z for which T=2^c/5^z lies in this interval, since the endpoint ratio 32/9<5. This uniqueness is important.

## 2. Two quantitative separation lemmas

Use natural logarithms in this proof. For a positive integer C, call d low-charge if c_d<=C.

(A) Large m. For a low-charge d, T_d!=1 by unique factorization, |T_d-1|>=5^(-C), and |log T_d| >= |T_d-1|/max(T_d,1) > (3/8)5^(-C). Also |log f_d|<=sum_{v odd>=1}5^(-mv) < 2*5^(-m). Thus if m>C+4, log F_d=log T_d-log f_d>=0 and log F_d>5^(-C-1). In particular F_d-1>5^(-C-1). By (1) there are fewer than 5^(C+1) such low-charge packets, regardless of m, u and b.

(B) Fixed m and eps; logarithmic separation by the first differing prime. If R and R' are distinct odd squarefree integers and q is their smallest differing prime factor, all terms with v<q in log G_m(R)-log G_m(R') cancel, and the coefficient at v=q is +1 or -1. Every remaining nonzero term has odd v>=q+2 and coefficient of absolute value at most 2. Since log(1+y)>=y/(1+y), log(1+y)<=y, x<=1/5,
```
|log G_m(R)-log G_m(R')|
 >= (5/6)x^q - 2*x^(q+2)/(1-x^2)
 >= (3/4)x^q. (3)
```
The same bound holds for f values with the SAME eps. No claim of separation across opposite eps is needed.

## 3. Forced finite prime prefix for a small-surplus packet

Fix C>=1, k>=1, M=C+4. Define B_0=M, B_(i+1)=B_i(B_i+M) for i>=0, L=B_(k-1)+M, delta=5^(-ML-1). Call d small-surplus if F_d-1<=delta; then log F_d<=delta. Part (A) excludes large m>M for low-charge small-surplus packets.

Fix a group m<=M. All d in this group have the same repeated prime powers: m/b is their product with each positive repeated exponent reduced by one. Its radical R_* divides m/b and is at most M. The remaining primes are optional distinct primes from u, not dividing m/b. Choose the first i optional primes of an actual d in increasing order, with i=0 allowed. Let d_i be the core consisting of the fixed repeated prime powers and those i optional primes. Then d_i|u, rad(d_i)=R_i, and b*d_i/rad(d_i)=m. Define D_i=m phi(R_i), eps_i=mu(R_i). The truncated target S=G_m(R_i)^eps=f_(d_i)^(eps*eps_i) is a rational number in [3/4,4/3]. It is NOT T_d: its numerator or denominator after reduction contains an ordinary prime from A_(d_i)>2 (A_(d_i) is coprime to 5 and has 2-adic valuation at most one). T_d is supported on 2,5 only. This remains true if the core is empty of primes, since b is a power of 2 and A_1=5^b+1>2. Its reduced denominator is <=2*5^D_i; that of T_d is <=5^C. Therefore cross multiplication gives
```
|T_d-S|>=1/(2*5^(D_i+C)),
|log T_d-log S| >= 3/(16*5^(D_i+C)) > 5^(-D_i-C-2). (4)
```
If the next optional prime q exists, the omitted terms have v>=q, hence
```
|log f_d-log S| <= x^q/(1-x^2)<2*5^(-m q). (5)
```
If none exists the left side is zero. Suppose i<k and R_i<=B_i. Then D_i<=m B_i<=M B_(k-1), and delta<=5^(-D_i-C-3). If no next prime exists, or q>R_i+C+4, equations (5) and log F_d<=delta yield
```
|log T_d-log S| <= delta + 2*5^(-D_i-C-4)
 <5^(-D_i-C-2),
```
contrary to (4). For the missing-prime case omit the second summand. The inequality m q>=D_i+C+4 uses m>=1 and D_i<=m R_i. Thus there must be a next prime q<=R_i+M, and R_(i+1)<=B_i(B_i+M)=B_(i+1). Induction from R_*<=B_0 proves that every low-charge small-surplus packet has at least k optional prime factors, all of its first k optional primes <=L. This works even with arbitrarily many other optional factors; the tail estimate is a geometric series over ALL odd integers.

## 4. Counting all packets, including arbitrary repeated exponents

For each m the allowed optional prime set has some size r_m, and exactly 2^r_m divisors d occur in that group. Indeed if q^j||d with j>=2 then v_q(m/b)=j-1 fixes that exponent, otherwise the exponent is independently 0 or 1 for each q|u not dividing m/b. Thus sum_m 2^r_m=tau(u).

In one group m<=M, fix c<=C and eps in {-1,+1}. The rational target T is fixed by c. A small-surplus packet has log f_d in [log T-delta,log T]. By (3) any two such packets must agree on EVERY optional prime <=L: if their first differing prime q<=L, the separation is >=(3/4)5^(-ML)>delta. By Section 3 a nonempty class has at least k specific present optional primes <=L. So it contains at most 2^(r_m-k) members (zero if r_m<k). There are at most 2C classes per group. Summing over m gives at most (2C/2^k)t small-surplus low-charge packets. The number of packets of any charge with surplus >delta is <1/delta by (1). Therefore the new uniform estimate is
```
#{d|u : c_d<=C} <= (2C/2^k)t + 5^(ML+1). (6)
```
The harmless weak inequality keeps integer endpoints simple. No lower bound on r_m or on omega(u) has been assumed, and large m groups were not dropped from the count.

Set k=ceil(log_2(8C)). If t>=4*5^(ML+1), at most t/2 packets have c<=C. Every packet has c>=1 and the other packets have c>=C+1, so
```
H >= (1+C/2)t,   a+1>=H,   3X+1>=H. (7)
```
More generally for every C,k equation (6) bounds the low-charge fraction. Taking k arbitrarily large for each fixed C shows #{c<=C}/t ->0 uniformly as t->infinity along exact balances. In particular H/t->infinity.

Explicit convenient threshold: B_i<= (2M)^(2^i)/2, by B_i>=M and B_(i+1)<=2B_i^2. Hence L<= (2M)^(2^(k-1)) <= (2M)^(8C). It suffices to assume
```
t >= 4*5^[ M*(2M)^(8C)+1 ], M=C+4. (8)
```
This is a finite integer threshold for every C, not a search cutoff. Taking C=floor(log log t/(16 log log log t)) for sufficiently large t satisfies (8): log of the exponent on 5 is at most (8+o(1))C log C=(1/2+o(1))log log t. Thus
```
H = Omega(t log log t / log log log t), a+1 >= H. (9)
```
For an explicit relative upper bound on t from any given a and C, combine (7) and (8): either t is below the threshold in (8) or t<=2(a+1)/(C+2). This is NOT an absolute upper bound on a.

## 5. Stronger multiplicity-dependent bound

Write r=omega(u). The large-m estimate in (A), and at most M small-m groups each of size <=2^r, also give the simpler estimate
```
#{c<=C} <= (C+4)*2^r + 5^(C+1). (10)
```
In particular if t>=4(C+4)2^r and t>=4*5^(C+1), then (7) follows without the very large threshold (8). Along sequences for which t/2^r->infinity this yields
```
H = Omega( t * min(t/2^r, log t) ).
```
For example u=q^j (q any odd prime, including varying q), t=j+1, r=1, so H=Omega((j+1) log(j+1)) as j->infinity, unconditionally in the exact single-hub balance. To see the general asymptotic take a positive integer C of order min(t/(8*2^r), log_5(t/4)/2); both conditions eventually hold when t/2^r->infinity.

## 6. Audit and limitations

Sources: M. V. Subbarao and L. J. Warren, Unitary Perfect Numbers, CMB 9 (1966), pp.147-153, DOI https://doi.org/10.4153/CMB-1966-018-4 (original definition, fixed 2-component finiteness); S. W. Graham, Unitary Perfect Numbers with Squarefree Odd Part, FQ 27 (1989), pp.317-322, https://www.fq.math.ca/Scanned/27-5/graham.pdf (bottom-up unique-supply paths). The page images for the relevant portions of both papers were inspected in this session. The cyclotomic normalization and unique-supply cancellation are inherited/rederived from [primitive-radical-gap](../primitive-radical-gap-20261204/PROOF.md) (blob 4906d85ae690b04065583c1f0ab724b15a286e5e). Also consulted [global-budget](../global-budget-20261204/README.md), [supply-and-anchors](../supply-and-anchors-20261204/README.md), the latest shared ledger entries on all-divisor order budgets and log bands, LEDGER_SOURCE and VERIFICATION. Starting ledger blob cc91137af4aefe547aa43fdfb7e87ae5b6ba8e99. The new step is the count over ALL multiplicity groups using separation of first differing exponent primes, a fixed rational target per charge, forced finite prefixes, and the joint abundance budget. No external transcendence theorem is used. Literature priority and exhaustive archive deduplication are not claimed.

The independent exact Python arithmetic checks cover 252 normalized packets (recursive division vs Möbius formula), 4536 protected rational core-gap inequalities, 600 prefix separation inequalities, 325 omitted-tail inequalities, 625 divisor-group families, and 100 threshold controls. These are regressions, not a proof of the universal theorem and not actual new H2 solutions. The manuscript above is the proof. Lean and Lake not present in the local environment; no new Lean kernel acceptance or axiom audit. Official H2 and the original conjecture remain OPEN: (9) is a lower charge-growth constraint, not a uniform upper bound. Families with bounded t but huge exponent primes, and unbounded a,e,H satisfying (9), are not excluded. Next use (6) and (10) jointly with the exact source budgets and cross-source collision constraints, rather than assuming a polynomial cap on M2/M5.
