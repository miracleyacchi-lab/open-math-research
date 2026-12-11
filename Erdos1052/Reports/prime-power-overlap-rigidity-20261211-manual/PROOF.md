# Two-sided p-adic matching and overlap rigidity of leaf-only cyclotomic packets

2026-12-11 JST. Status M (paper proof using unconditional published results), C (synthetic exact modular regressions), O (original H2 and root problem open). Starting research main da859f951f4f54c2eb6171f93bb195083d89f533, shared ledger f52abf45bf2d5b1e85daa7e668b612d24822f8b3, official R2 source freshly read f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and .R2.H1/.R2.H2 unchanged. Odd-e subdomain only; no changes to literal official assumptions. Targeted comparison, not archive-wide reproof or priority audit. Dependencies: ../prime-power-wieferich-uniform-20261211-manual/PROOF.md (f34bf3f505292ec89c8ea2d846d781f8d7f8e47e), ../prime-pair-anchor-radical-20261211/PROOF.md (5341cc7ddb754e48fb4bf19530d065bca2f93dc4), ../all-divisor-order-20261204/README.md (882fdc29c17184d4ca3d4f64d59474b3891135a6), ../mixed-leaf-bound-20261203/README.md (5209a7d6d6f8599c851ce842560344f89f2fa76f). New contributions: two-sided local valuation matching without a lower bound on either valuation, exclusion of further high layers, and opposite-short-order obstruction for overlapping packet indices. No assertion that every packet is leaf-only, or any global bound on R5.

## 1. Setup and mass

Exact single-five balance E: (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a>=1, e>1 odd, P distinct ordinary odd primes outside 5. Unique ordinary supply; 3 is supplied by the five-source, every other p=1 mod3, 3 does not divide e by LTE. Every prime q|e is 1 mod6 by reducing (5^q+1)/6 mod3. For d>1 dividing e, Q_d=Phi_(2d)(5) is >1, odd, 5-free and squarefree, with disjoint prime supports for distinct d and ord_p(5)=2d for each p|Q_d (a smaller half-order would cause duplicate supply). Leaf-only means every root p|Q_d has p+1 supported on 2,5. Pure roots are p=2^h-1, mixed p=2*5^w-1 with even w>0, by quadratic reciprocity and mod3. Thus for pure roots d|2^(h-1)-1; for mixed d|5^w-1. For d=q^j, define H=sum pure h, k=#pure, r=#mixed, W=sum mixed w, T=H-k, lambda=log2(5). As in previous report, Q_d F=2^(H+r)5^W, F=prod_(p|Q_d)(1+1/p)<2. Mixed w^2<d/lambda from Euclidean division d=tw+s: 2^t+5^s is a positive multiple of p, so 2^t>5^w. Distinct pure h and distinct even w yield k<2sqrt(d), r<sqrt(d)/2 and W<=d/(4lambda)+sqrt(d/lambda)/2. Q_d>(5/6)5^((1-1/q)d), 2Q_d<5^d. For q>=2^14 these give 2d<T<2.5d (previous mass lemma) and W<d/8 (use lambda>23/10 and sqrt(d)>=128). Let B=(5/6)(q-1)q^(j-1)-2W, integral since q=1 mod6. Then 0<B<d, so neither T nor B is divisible by q^j.

## 2. Two-sided matching by q-adic logarithms

Write u_b=v_q(b^(q-1)-1) and L_b=log_q(b^(q-1))/(q-1), with log_q the convergent q-adic logarithm, v_q(L_b)=u_b. For a pure or mixed leaf p=2b^z-1, take z=h-1 or w. Since q^j|b^z-1 and ord_q(b)|z, LTE gives v_q(b^z-1)>=max(j,u_b). From
 p/b^(2z)=1-(b^z-1)^2/b^(2z)
and the additive logarithm on principal units, log_q p=2z L_b mod q^(2max(j,u_b)). This argument works even when u_b<j. Put x=5^(q^(j-1)). Q_d-1=x(x^(q-1)-1)/(x+1), v_q(Q_d-1)=s=u5+j-1. We have x=5 mod q^u5 and x+1 is a unit. On principal units, log_q(1+y)=y mod q^(2v_q(y)) for q>=7. Consequently log_q Q_d=(5/6)(q-1)q^(j-1)L5 mod q^(u5+j): both 2s and s+u5 are >=u5+j. With v=min(u2,u5), summing all root logarithms gives
 2T L2 = B L5 mod q^(v+j).
If u5>=u2+j then q^j|T; if u2>=u5+j then q^j|B. Both contradict section 1. Therefore |u2-u5|<j for every leaf-only prime-power packet with q>=2^14. No preliminary condition u2>=j or u5>=j. For j=1 equality recovers the known first-layer matching.

## 3. Normalized short-order restriction for all odd d

Let A=2^44, ell(d)=bitlength(d), m(d)=P^-(d) if squarefree and d/rad(d) otherwise. In either case m(d)>=P^-(d). Inherited Mobius formula Q_d/5^phi(d)=prod_(f|d)(1+5^-f)^mu(d/f). Remove the f=1 term by gamma=(5/6)^mu(d), rho=gamma Q_d/5^phi(d). Every remaining active exponent f>=m(d); |ln rho|<=(5/4)5^-m(d), |rho-1|<(5/2)5^-m(d). For leaf-only Q_d, 2^H'5^W=Q_d F where H' is the sum of all two-adic leaf charges. Lambda=rho F-1=gamma*2^H'*5^(W-phi(d))-1 is nonzero (3-valuation if squarefree, 2-valuation H'>0 otherwise). H',W,|W-phi(d)|<4d. Apply Matveev's real-field bound, Bugeaud-Mignotte-Siksek, Annals 163 (2006), Theorem 9.4, p989; D=1, at most 3 positive rational bases, heights <=1,2,2, B<=4d. Constant 1.4*30^6*3^4.5*4<10^12. Hence ln|Lambda|>-10^12(1+ln(4d)). With p_min the least root, F-1<=2sum 1/p<8d/p_min, so |Lambda|<=(8d+5)2^-min(m(d),log2 p_min). Comparing gives
 min(m(d),ord_d(2),ord_d(5)) < A(1+ell(d)). (L)
The last step uses ord_d(2)|h-1 for a pure least root and ord_d(5)|w for a mixed one. This combines existing squarefree and nonsquarefree order estimates; the core use of Matveev is credited to earlier reports. Call d eligible if m(d)>A(1+ell(d)); an eligible leaf-only d has a short base b in {2,5} with ord_d(b)<A(1+ell(d))<=2A log2 d.

## 4. Strengthened earliest-layer theorem

For EVERY leaf-only prime-power layer, max(u2,u5)<=Uj, U=6A+1. For q<2^14 the trivial q^u_b<b^(q-1) suffices; it also suffices if q<=2Aj log2 q. Otherwise (L) forces ord_(q^j)(b)<2Aj log2 q<q, so j<=u_b and ord_(q^j)(b)=ord_q(b), by exact lifting. As q^u_b divides b^ord_q(b)-1, u_b<6Aj, and the other valuation is <u_b+j by section 2.

Let j0 be the earliest leaf-only layer for q in an actual solution. Every such j<2u5 by the inherited mandatory mixed-leaf and square-root bound, so j<2Uj0. If q>4AUj0 log2 q, every leaf-only q^j is eligible, and its short base forces j<=u_b. In particular j<=max(u2,u5)<=u5+j0-1 (section 2 at j0). If j0=1, then j>u5 is excluded rather than only j>=2u5. The assertion is about nonleaf witnesses in actual packets; it makes no claim about the maximum q or nonleaf count.

## 5. Overlap rigidity and mixed-subset exclusion

Use Corvaja-Zannier's S-unit gcd theorem in the form log gcd(2^r-1,5^s-1)=o(max(r,s)) as max(r,s)->infinity for positive integers r,s. This follows from their lower-bound-for-height theorem (Monatsh. Math. 144 (2005), 203-224), as stated in Corvaja's 2010 Kyoto survey Theorem 3 p2: the pair (2^r,5^s) is multiplicatively independent in the fixed group generated by 2,5. The height of the reduced ratio is log max(2^r-1,5^s-1) minus log gcd; hence the claimed uniform little-o. This is the varying-exponent theorem, not merely the equal-exponent BCZ statement.

Fix eta>0. There exists D0(eta) such that no two eligible leaf-only indices d1,d2 with D=max(d1,d2)>=D0 and gcd(d1,d2)>=D^eta can have opposite short bases. Indeed if b1=2,b2=5, let r=ord_d1(2),s=ord_d2(5). Both <=2A log2 D, while gcd(d1,d2) divides gcd(2^r-1,5^s-1). Its log is >=eta ln D, contradicting the S-unit bound uniformly as D->infinity. This also gives uniqueness of the short base for each sufficiently large eligible leaf-only index by taking d1=d2. No bound on number of roots is used. Threshold is ineffective.

Under the large-q condition in section 4, all leaf-only q^j share a unique short base for sufficiently large q, uniformly in j0: j0<=j<2Uj0 implies gcd(q^j,q^k)>=max(q^j,q^k)^(1/(2U)). Apply the overlap theorem with eta=1/(2U).

Fix T0>=1 and integer k0>=2. For X sufficiently large (depending only on T0,k0), take the primes q|e in [X,X^T0] with leaf-only Q_q. Partition by their unique short bases, into groups of sizes N2,N5. Every subset of 2..k0 such primes containing both types has a packet Q_d, d=product of its primes, which is NOT leaf-only: d is eligible since its least prime is >=X and ln d<=T0*k0 ln X. For each selected q, gcd(q,d)=q>=d^(1/(T0*k0)). If Q_d were leaf-only, its short base would have to agree with every selected q, impossible. Distinct subsets give disjoint packets. Thus with R5 the number of nonleaf true five-source roots (not official K),
 R5 >= sum_(i,j>=1,i+j<=k0) binom(N2,i) binom(N5,j).
In particular R5>=N2*N5. For R5=0 opposite types cannot coexist in any such polynomial band; with fixed R5 both groups cannot grow without bound. No assumption of a priori bounded R5 in the inequality. This eliminates mixed-type leaf-only configurations, but leaves same-type configurations and nonleaf packets, and does not prove absolute finiteness.

## 6. Verification / scope

Executed Python exact modular regressions twice, identical output: new_log_row=2310 new_log_packet=77 previous_binomial_rows=418 previous_product_rows=24 exact_constants=PASS. The 442 old tests were replayed in this turn; the 2387 new tests check the two local log congruences, not actual UPN witnesses or a substitute for the analytic theorem. Reproduction core below. No Lean compilation, no official checker, no submission. No entire H2 child is claimed closed. No official assignment change. Compact immutable research note; no overwrite of ledger or prior work.

```python
from fractions import Fraction as F
def vp(a,q):
    assert a!=0
    a=abs(a); k=0
    while a%q==0: a//=q;k+=1
    return k
def log1(x,q,N):
    M=q**N; y=(x-1)%M
    assert y%q==0
    v=0
    for k in range(1,2*N+1):
        t=vp(k,q); qt=q**t; z=pow(y,k,M*qt)
        assert z%qt==0
        v=(v+(-1)**(k+1)*(z//qt)*pow(k//qt,-1,M))%M
    return v
def L(b,q,N):
    M=q**N
    return log1(pow(b,q-1,M),q,N)*pow(q-1,-1,M)%M
def order(b,q): return next(i for i in range(1,q) if pow(b,i,q)==1)
qs=[7,13,19,31,37,73,97,109,193,1093,3511]
rowtests=packettests=0
for q in qs:
    for b in [2,5]:
        u=vp(b**(q-1)-1,q); r=order(b,q)
        assert vp(b**r-1,q)==u
        for j in range(1,8):
            N=2*max(j,u); M=q**N
            for c in range(1,16):
                z=r*q**max(0,j-u)*c; p=(2*pow(b,z,M)-1)%M
                assert p%q**max(j,u)==1
                assert (log1(p,q,N)-2*z*L(b,q,N))%M==0
                rowtests+=1
    u=vp(5**(q-1)-1,q)
    for j in range(1,8):
        N=u+j; M=q**N; x=pow(5,q**(j-1),M)
        Q=(pow(x,q,M)+1)*pow(x+1,-1,M)%M
        C=5*(q-1)//6*q**(j-1)
        assert (log1(Q,q,N)-C*L(5,q,N))%M==0
        assert Q%q**(u+j-1)==1
        packettests+=1
assert 2**23<5**10 and 5**2<2**5
c=F(23,10)*(1-F(1,2**14))-F(9,4)
assert c*128**2-4*128-3>0 and 2*c*128-4>0
assert F(5,46)+F(1,256)<F(1,8)
assert F(5,6)*(1-F(1,2**14))-F(1,4)>0
assert (F(7,5)*30**6*4)**2*3**9<10**24
oldrow=oldprod=0
for q in qs:
    for b in [2,5]:
        u=vp(b**(q-1)-1,q); r=order(b,q); mod=q**(2*u)
        for k in range(1,20):
            z=k*r
            assert ((q-1)*(pow(b,z,mod)-1)-z*(pow(b,q-1,mod)-1))%mod==0
            oldrow+=1
        for j in range(1,u+1):
            mod=q**(u+j); prod=1; zs=[r,3*r,7*r,11*r]
            for z in zs: prod=prod*(2*pow(b,z,mod)-1)%mod
            assert ((q-1)*(prod-1)-2*sum(zs)*(pow(b,q-1,mod)-1))%mod==0
            oldprod+=1
print(f'new_log_row={rowtests} new_log_packet={packettests} previous_binomial_rows={oldrow} previous_product_rows={oldprod} exact_constants=PASS')
```

Sources: https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf (Theorem 9.4, page image inspected); https://www.kurims.kyoto-u.ac.jp/~kyodo/kokyuroku/contents/pdf/1710-01.pdf (Theorem 3, page image inspected); https://www.erdosproblems.com/1052 ; https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; exact official reduction https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean .
