# Normalized small-core packet packing; uniform extension to the official single-repeated-prime branch

2026-12-11 JST. M (paper deduction using unconditional Matveev), C (exact finite synthetic regressions), O (open original H2 and root problem). Starting and prepublication research main d6848c0d5ce40513ed887355c4e49157b9c67f32, ledger f52abf45bf2d5b1e85daa7e668b612d24822f8b3, official assigned R2 f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 freshly read. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and .R2.H1/.R2.H2 unchanged. Odd-e subdomain, plus separate broader single-repeated-odd-prime result. No full archive-wide reproof or novelty claim. Dependency: ../dyadic-anchor-leaf-packet-packing-20261211-manual/PROOF.md (162bc9b8ef07b8f3fd582e5e0fe51e9952666c22), saved successfully in the prior interrupted chat; ../prime-power-overlap-rigidity-20261211-manual/PROOF.md (78fb192f53969a52cf89001b1f23aecc604d553c). New: remove the *entire* small-prime core normalizer, allow small factors of the index, explicit clipping of ineligible multiplicities, uniform generalization to the official bounded repeated-base family. The count is not an upper bound on R5 or the official exception count K.

## 0. Independent official-tree result

Read merged PR https://github.com/lefttosolve2/open-math-agents/pull/171716 (merged 2026-12-01T20:05:40Z), Hargrave's R49, exact reduction R49.H2.R1 (2fbe02a2588d83bd840b092671c0ca2815c3e1ef), and all three proof files R49.H2.R1.H1/H2/H3 on upstream main (f094aaf96a48f96337cf33cd990b18d6483f5895, a9b833d2dde820346c5342fe3ddcbb6f699deafc, 3aca2c41407c418682101be0be1ff638353659c2). Each ends in the corresponding OMA.solution. H1 restricts the sole repeated odd prime beta>=1269 to (65537, v2(a)=4) or (167772161,v2(a)=23); H2/H3 exclude the respective cases. Thus the *combination of these existing official proofs* gives beta<1269 for every UPN with exactly one repeated odd prime. This is not a new theorem attributable to the current chat and the files were not independently rebuilt. Remaining R49.H2.R1.H4.R1 (e63faf8d8051958e02bd948fb612e5f928ca534d) divides beta<1269 into exponent two and exponent >=3; it does not settle the assigned beta=5,e>=41. Hargrave, Unitary perfect numbers with nearly squarefree odd part (2026), concept DOI 10.5281/zenodo.24709184. Zenodo record 24713536 and API/DOI retrieval failed, so no unexamined claim from the paper is used as a theorem. Secondary source https://vibemathlab.com/news/erdos-problem-1052-unitary-perfect-cube-case-lean-2026-12, 2026-12-01. Root remains open on https://lefttosolve.com/p/Erdos1052.erdos_1052 and https://www.erdosproblems.com/1052.

## 1. Setup

Let beta be the only repeated odd prime, n=2^a beta^e prod_P p, e>1 odd, P distinct odd primes outside beta, and assume exact unitary balance (2^a+1)(beta^e+1)prod_P(p+1)=2^(a+1)beta^e prod_P p. Use either beta=5 (A=2^44, C=8) or any prime 3<=beta<1269 (A=2^49,C=24), the latter covering the remaining single-repeated-prime domain by section 0. Odd exponent needed; do not extend to even e without separate arguments. For odd d|e, let Q_d=Phi_(2d)(beta), rho_d=Q_d/beta^phi(d), Q_1=beta+1. Every Q_d, d>1, is odd (the entire 2-adic source factor lies in Q_1 by odd LTE), >1 and beta-free. Unique supply gives distinct prime factors and disjoint root sets across packets, each root ord_p(beta)=2d: a smaller half-order divides d and would duplicate ordinary supply. Leaf-only means each p|Q_d has successor supported on 2,beta. Pure p=2^h-1; mixed p=2^h beta^w-1, w>0. If h>=2 then p=3 mod4, p=-1 mod beta. Quadratic reciprocity gives (beta/p)=1 whether beta is 1 or 3 mod4; this contradicts ord_p(beta)=2d (d odd) when p=3 mod4. Thus h=1 for mixed, and either type is p=2*b^z-1, b=2 or beta, z>0 (pure h=1 cannot be prime). In both types d|b^z-1, z<log2 p. Every leaf-only packet satisfies Q_d F=2^H beta^W, F=prod_(p|Q_d)(1+1/p)<2, H>=1.

## 2. New normalization allowing a small-prime core

For coprime odd s,t with t>1 and st=d|e, set m(t)=least prime factor of t when squarefree, t/rad(t) otherwise. Mobius formula rho_d=prod_(f|d)(1+beta^-f)^mu(d/f). Write f=f_s*f_t. The factors with f_t=1 multiply to rho_s^mu(t), so
 G=rho_d/rho_s^mu(t)
 =prod_(f|d, gcd(f,t)>1)(1+beta^-f)^mu(d/f).
Every active f on the RHS is >=m(t). Thus |ln G|<=beta/(beta-1)*beta^-m(t), |G-1|<3 beta^-m(t). Note m(t)>=P^-(t), even if s has very small prime factors. This differs from the earlier normalization, which removed only the f=1 term.

With gamma=rho_s^-mu(t), Lambda=G F-1=gamma*2^H*beta^(W-phi(d))-1. If mu(t)=0, H>0 proves Lambda!=0. If mu(t)!=0 and s>1, Q_s has an ordinary odd prime factor, so its valuation proves nonvanishing. If s=1, Q_1=beta+1: nonvanishing is automatic if beta+1 has an odd factor, or mu(t)=-1, by ordinary or two-adic valuation. For beta=5 this covers everything.

General beta exceptional case: s=1, mu(t)=+1, beta+1=2^h0 and Lambda=0 implies H=h0<=11 and W=phi(d)-1. Every mixed exponent w satisfies w^2<d: write d=kw+r, 0<=r<w; because beta^d=-1 mod p and 2 beta^w=1 mod p, p divides 2^k+beta^r, so 2^k>=p-beta^r>beta^w. The number of mixed roots is <=H, giving W<=11 sqrt(d). For every odd d, phi(d)>=d^(3/5), by (p-1)^5>=p^3 for primes p>=3 and multiplicativity. Hence d^(3/5)<=1+11 sqrt(d)<=12 sqrt(d), implying d<=12^10<2^49=A. Such d cannot meet the eligibility condition below. This handles all Mersenne repeated bases, including beta=3, without any conjecture.

For nonzero Lambda, apply Matveev's real-field estimate as printed in Bugeaud-Mignotte-Siksek, Annals 163 (2006), Theorem 9.4, p989 (statement and page image freshly inspected at https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf). For beta=5, gamma height and absolute logarithm <=3 phi(s) since |ln rho_s|<=1/4 and ln5<2. Use at most three positive rational bases, field degree 1, heights 1,2,3phi(s), exponent bound 4d. 1.4*30^6*3^4.5*6<10^12. Thus ln|Lambda|>-10^12 phi(s)(1+ln(4d)). For general beta<1269, use heights 1,8,9phi(s), exponent bound 13d, because log2 beta<11, |ln rho_s|<=1/2 and Q_d F<4 beta^d. The coefficient 1.4*30^6*3^4.5*72<2^44. Hence ln|Lambda|>-2^44 phi(s)(1+ln(13d)). Zero-coefficient or gamma=1 factors may be removed. For the rational height bound, max(Q_s,beta^phi(s))<=exp(phi(s)ln beta+1/2), and reduction of the rational cannot increase height.

Let p_min be the smallest actual root. Since F-1<=2 sum 1/p, and H bounds the number of roots, |Lambda|<=6 beta^-m(t)+26d/p_min (for beta=5, use 5*5^-m(t)+8d/p_min since |G-1|<(5/2)5^-m(t)). Compare the real lower bounds using ln2>1/2, 1+ln(13d)<=bitlength(d)+4 and ln(26d+6)<=bitlength(d)+5; analogous smaller estimates for beta=5. With the chosen A, whenever
 m(t)>A phi(s)(1+bitlength(st))  (E)
 the packet is non-exceptional and
 log2 p_min < A phi(s)(1+bitlength(st)) <= 2A phi(s) log2(st). (P)
The last inequality holds for every odd st>=3. This is an actual smallest-root conclusion, not just an estimate on a multiplicative order. It is the new small-core local lemma.

## 3. Anchor counting over all divisors

Write e=u v, gcd(u,v)=1, v>1. r=omega(v), S=sum_(q|v) bitlength(v_q(v)), c=min{j>=0: P^-(v)^j>=u}. Set kappa=2r+c. For each eligible pair s|u,t|v,t>1 satisfying (E), with leaf-only Q_(st), select its minimum root. Assign t to a largest prime-power component q^j (deterministic ties) and let h=floor(log2 j), T=q^(2^h). Then T|t and t<T^(2r), hence st<T^kappa since u<=T^c. In the class (s,q,h), the selected p=2*b^z-1 satisfies z<2A phi(s) kappa log2 T by (P) and T|b^z-1. If gcd(T,b)>1 no such root; otherwise ord_T(b)|z and ord_T(b)>log2 T/log2 b. Thus at most 2A phi(s) kappa log2 b possible z per b. Add b=2,beta: at most C A phi(s) kappa distinct actual roots, C=8 for beta=5, C=24 for general beta<1269. Because each p determines d through ord_p(beta), different d cannot reuse a selected root even across solutions. There are <=S possible (q,h) classes; sum phi(s)=u over s|u. Thus eligible leaf-only packets among the whole rectangle s|u,t|v,t>1 number at most
 C A u (2r+c) S. (Count)
Let E_(u,v) count all eligible pairs, and R_beta be the number of nonleaf TRUE ordinary roots of beta^e+1. Disjointness gives
 R_beta >= E_(u,v) - C A u(2r+c)S. (1)
In particular if P^-(v)>A phi(u)(1+bitlength(e)), all pairs are eligible; phi(s)<=phi(u), m(t)>=P^-(v). Since phi(u)>=sqrt(u) for odd u, c<=2. Also S<=2 log2 tau(v). Consequently
 R_beta >= tau(u)(tau(v)-1) - 4 C A u (r+1) log2 tau(v). (2)
For beta=5 the error coefficient is 32A; for all remaining beta it is 96A. This includes a fixed or sufficiently small growing core u with arbitrary small prime divisors. Previously only the rough v packets, not the entire tau(u) by tau(v) rectangle, were counted. For fixed u and tau(v)->infinity under the displayed roughness condition, R_beta>= (1-o(1)) tau(e), even when every large packet chooses the same short base.

## 4. Exact clipping without any roughness assumption

Set B=A phi(u)(1+bitlength(e)), m_q=v_q(v), D=prod_(q|v) min(m_q+1, 2+floor(log_q B)). Logs in D can be computed by integer powers. If a pair is ineligible, m(t)<=B, so t/rad(t)<=B (also for squarefree t). This entails every exponent j of q in t satisfies j<=1+floor(log_q B), giving at most D possible t, including 1, hence <=D-1 nontrivial ones. Therefore E_(u,v)>=tau(u)(tau(v)-D). From (1),
 R_beta >= tau(u)(tau(v)-D) - C A u(2r+c) S. (3)
This is fully unconditional on the odd-exponent single-repeated-prime domain. In particular u=1 gives R_beta>=tau(e)-D-2 C A omega(e) S. If max multiplicity m satisfies m/log(log(e))->infinity along a sequence e->infinity, then D/tau(e)<=min(1,(2+floor(log_q B))/(m+1))->0 at the corresponding q. The error O((log tau(e))^2)/tau(e) also tends to zero (omega(e)<=log2 tau(e), S<=2log2 tau(e)). Thus liminf R_beta/tau(e)>=1 on this regime. In particular if the exponent-prime alphabet is finite and fixed, e->infinity has m comparable to ln e, and this forces unbounded R_beta. Since R_beta<=L, fixed L excludes that type of escape. The known even-e result for beta>=5 has R_beta>=tau(oddpart(e)) and is separate, not newly proved here. Equation (3) may be uninformative for squarefree e with small prime factors or few enormous prime factors; it does not settle fixed-e unbounded-a or the original leaf cap.

## 5. Actual verification

Two identical runs of the first exact Python checker: constants=PASS normalized_products=198 anchor_rows=1036260 anchor_groups=21096 clipping_cases=3120. Two identical runs of the second checker: general_constants=PASS beta_normalized_products=770 exceptional_sign_controls=8. All are finite arithmetic/synthetic divisor-lattice tests; no claim of genuine UPN examples, analytic-theorem verification, or Lean compilation. Core test reproduction below. The local container used Python and SymPy. No official submission, no assignment change. Compact new independent markdown file only (storage-equivalent path/size checks, not a full remote-repository storage audit).

```python
from fractions import Fraction as F
from itertools import product
from math import gcd,prod
from sympy import divisors,factorint,mobius,totient
A=2**44
assert (F(7,5)*30**6*6)**2*3**9<10**24
assert 2*(10**12*6+7)<A*4 and 2*(10**12+1)<A
assert (F(7,5)*30**6*72)**2*3**9<(2**44)**2
assert 2*(2**44*6+7)<2**49*3
assert 12**10<2**49 and F(2,3)**5*9>1
def packet(beta,n):
    Q=F(1);rho=F(1);ph=int(totient(n))
    for f in divisors(n):
        mu=int(mobius(n//f))
        Q*=F(beta**f+1)**mu
        rho*=F(beta**f+1,beta**f)**mu
    assert Q.denominator==1 and rho==Q/beta**ph
    return Q,rho
norm=0
for s in (1,7,13,19,49,91,127):
    _,rs=packet(5,s)
    for t in range(7,120,2):
        if gcd(s,t)!=1 or gcd(t,15)!=1:continue
        _,rd=packet(5,s*t)
        rem=prod(F(5**f+1,5**f)**int(mobius(s*t//f))
                 for f in divisors(s*t) if gcd(f,t)>1)
        assert rem==rd/rs**int(mobius(t))
        rad=prod(factorint(t));m=min(factorint(t)) if rad==t else t//rad
        assert abs(rem-1)<F(5,2*5**m);norm+=1
rows=groups=clips=0
for k in range(1,5):
    qs=(7,13,19,31)[:k]
    for ms in product((1,2,3,5,8),repeat=k):
        S=sum(j.bit_length() for j in ms);tau=prod(j+1 for j in ms)
        assert 2**S<=tau*tau
        for u in (1,11,11**3*17):
            c=0
            while qs[0]**c<u:c+=1
            keys=set()
            for js in product(*(range(j+1) for j in ms)):
                t=prod(q**j for q,j in zip(qs,js))
                if t==1:continue
                i=max(range(k),key=lambda i:qs[i]**js[i])
                h=js[i].bit_length()-1;T=qs[i]**(2**h)
                assert t%T==0 and u*t<T**(2*k+c)
                keys.add((i,h));rows+=1
            assert len(keys)<=S;groups+=len(keys)
        for B in (1,7,100,10000):
            caps=[]
            for q,m in zip(qs,ms):
                j=0
                while q**(j+1)<=B:j+=1
                caps.append(min(m+1,2+j))
            actual=sum(prod(q**max(0,j-1) for q,j in zip(qs,js))<=B
                       for js in product(*(range(j+1) for j in ms)))
            assert actual<=prod(caps);clips+=1
print(norm,rows,groups,clips)
cases=exceptional=0
for beta in (3,5,7,11,13,17,31,127,1021,1267):
    for s in (1,3,5,7,9,15,21):
        Qs,rs=packet(beta,s)
        if s>1:assert Qs.numerator%2 and gcd(Qs.numerator,beta)==1
        for t in range(3,32,2):
            if gcd(s,t)!=1:continue
            _,rd=packet(beta,s*t)
            rem=prod(F(beta**f+1,beta**f)**int(mobius(s*t//f))
                     for f in divisors(s*t) if gcd(f,t)>1)
            assert rem==rd/rs**int(mobius(t))
            rad=prod(factorint(t));m=min(factorint(t)) if rad==t else t//rad
            assert abs(rem-1)<F(3,beta**m)
            if s==1 and int(mobius(t))==1 and ((beta+1)&beta)==0:
                assert (beta+1).bit_length()-1<=11 and int(totient(t))**5>=t**3
                exceptional+=1
            cases+=1
print(cases,exceptional)
```

The reproduction core consolidates the two actual local checkers; additional individual height and sign assertions in the executed versions are described above. Remaining objective: a contradiction or independently bounded resource that also treats the few-large-prime, nonleaf-root and fixed-e regimes. No absolute bound on a, e, L, K or R_beta and no official node closure is claimed.
