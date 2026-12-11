# Dyadic anchor packing for leaf-only cyclotomic packets

2026-12-11 JST. M (paper proof using unconditional Matveev), C (synthetic exact regressions), O (official targets open). Starting research main 3f2fdcdc526a2f82dfb53409c543d88c5a0944f7; ledger f52abf45bf2d5b1e85daa7e668b612d24822f8b3; official R2 reread f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6. Exact target Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2 and .R2.H1/.R2.H2 unchanged. Odd-e subdomain of the exact single-five balance; even-e comparison inherited. Targeted review, not an exhaustive archival or priority audit. Prior work: ../prime-power-overlap-rigidity-20261211-manual/PROOF.md (78fb192f53969a52cf89001b1f23aecc604d553c); ../all-divisor-order-20261204/README.md (882fdc29c17184d4ca3d4f64d59474b3891135a6); ../prime-pair-anchor-radical-20261211/PROOF.md (5341cc7ddb754e48fb4bf19530d065bca2f93dc4); ../logarithmic-divisor-packing-20261205/PROOF.md (bfbd2bc5b8075a094da64aea486106327502bf3b); ../relative-packet-count-20261209/PROOF.md (48e743149cd4a95576027c4da7ed555cea383eaf); ../leaf-packet-attribution-20261205/PROOF.md (53a537a06ec0ec921fb040b76d4e6bf9c69db0f3). The new contribution is counting distinct actual minimum-root witnesses by common prime-power anchors in dyadic exponent bands, independent of short-base matching, charge bounds or Wieferich hypotheses.

## 1. Inherited local estimate, with explicit witness

Assume (2^a+1)(5^e+1) prod_P(p+1)=2^(a+1)5^e prod_P p, a>=1, odd e>1, P distinct odd primes excluding 5. Ordinary primes have unique suppliers. Since 3 is supplied by the five-source, 3 does not divide e (LTE); every other ordinary prime is 1 mod 3. For each prime q|e, (5^q+1)/6=q mod 3, is odd and 3-free, and its factors are ordinary primes 1 mod 3. Thus q=1 mod 6, q>=7. For each d>1 dividing e let Q_d=Phi_(2d)(5). These factors are odd, 3-free, squarefree and pairwise coprime, and all p|Q_d have exact order ord_p(5)=2d: otherwise the same ordinary prime would occur in a lower-index packet. Call Q_d leaf-only if each root p has p+1 supported on 2,5. Pure leaves are p=2*2^z-1, z=h-1>0, and mixed leaves p=2*5^z-1, z=w>0: for mixed roots, quadratic reciprocity gives (5/p)=1 and even order forces p=1 mod 4, hence v2(p+1)=1. In both cases d|b^z-1 (b=2 or 5) and z<log2 p. The root p itself determines d uniquely even across different exact balances.

Let A=2^44, ell(d)=bitlength(d), m(d)=P^-(d) if d is squarefree, d/rad(d) otherwise. By the normalized Mobius formula rho=(5/6)^mu(d) Q_d/5^phi(d), all remaining exponents f in the product for rho are >=m(d). Hence |ln rho|<=(5/4)5^-m(d), |rho-1|<(5/2)5^-m(d). Exact leaf-only multiplication gives Q_d F=2^H5^W, F=prod_(p|Q_d)(1+1/p)<2. For Lambda=(5/6)^mu(d) 2^H5^(W-phi(d))-1, nonvanishing follows from the 3-valuation when squarefree, from H>0 otherwise. H,W,|W-phi(d)|<4d. Matveev (Bugeaud-Mignotte-Siksek, Annals 163 (2006), Thm 9.4 p989; real rational field, at most 3 bases, heights <=1,2,2, coefficient bound 4d) yields ln|Lambda|>-10^12(1+ln(4d)); constant 1.4*30^6*3^4.5*4<10^12. The other direction is |Lambda|=|rho F-1|<5*5^-m(d)+8d/p_min, since F-1<=2 sum 1/p and root count <4d. Comparing, using ln2>1/2, proves min(m(d),log2 p_min)<A(1+ell(d)). Call d eligible if m(d)>A(1+ell(d)). For eligible leaf-only d the selected minimum root has z<2A log2 d. This section is inherited local mathematics, not claimed new.

## 2. NEW: anchor interval packing

Fix any t>1 coprime to 10 and real K>=1. Across all possible actual balances, among eligible leaf-only indices d satisfying t|d and t<=d<=t^K, there are at most 8 A K distinct indices. Indeed each selected root p=2*b^z-1 has ord_t(b)|z and z<2A K log2 t. Since b^ord_t(b)-1>=t, ord_t(b)>log2(t)/log2(b), at most 2A K log2 b candidate z occur for this b. Sum over b=2,5 to get <8 A K. Distinct d cannot reuse p by exact order 2d. No opposite-base assumption; applies across solutions, not merely within one. If t is not coprime to 10 the index family is empty.

## 3. NEW: logarithmic divisor-lattice packing

For v>1 dividing e, write v=prod q_i^m_i, k=omega(v), S=sum_i bitlength(m_i), tau=tau(v). Assign each eligible leaf-only d|v,d>1 to a largest prime-power component q_i^j of d (fix deterministic tie-breaking), with 2^s<=j<2^(s+1). Anchor t=q_i^(2^s) divides d and t<=d<t^(2k). For each (i,s) the preceding theorem gives <=16 A k eligible leaf-only indices. There are at most S such pairs. Since S<=2 log2 tau, the total number of eligible leaf-only indices <=16 A k S<=32 A k log2 tau. Put E(v)=#{d|v:d>1, m(d)>A(1+ell(d))}, and R5=#nonleaf ordinary true five-source roots. Distinct non-leaf-only packets require distinct nonleaf roots, so
 R5 >= E(v)-16 A k S.
In particular, if P^-(v)>A(1+ell(v)), all d>1 are eligible (m(d)>=P^-(d)). Thus
 R5 >= tau(v)-1-32 A omega(v) log2 tau(v) >= tau(v)-1-2^49(log2 tau(v))^2.
This is effective, requires no bound on R5 or either short base, and is stronger than opposite-base subset counting in the many-rough-divisor regime. For tau>=2^64, use h=floor(log2 tau)>=64 and 2^49(h+1)^2+1<2^(h-2), initially at h=64 and thereafter by (h+2)^2<2(h+1)^2. In particular R5>=tau/2; every rough v satisfies tau(v)<=max(2^64-1,2R5). In a sequence with rough tau(v)->infinity, at most O((log tau)^2) of the packets are leaf-only. This excludes an all-leaf-only family with unbounded rough divisor count, not arbitrary e.

## 4. NEW: arbitrary multiplicities and small prime factors

If q^m||v and q^(ceil(m/2)-1)>A(1+ell(v)), every divisor of v containing q^ceil(m/2) is eligible (it is nonsquarefree and d/rad(d) is large). There are >=tau(v)/2 such divisors, even if v also has small prime factors. Thus R5>=tau(v)/2-2^49(log2 tau(v))^2. In particular tau(v)>=2^64 implies R5>=tau(v)/4.

For an arbitrary prime-power divisor q^m of e, every layer j>=20 is eligible, since q>=7 and q^(j-1)/(1+ell(q^j))>=7^(j-2)/(j+1)>A (check at j=20 and monotonically thereafter). Apply the lattice theorem with v=q^m to bound the total leaf-only layers by 19+16 A bitlength(m). Distinct prime-power layers over different q remain disjoint. Summing gives
 R5 >= Omega(e)-19 omega(e)-16 A sum_(q|e) bitlength(v_q(e)).
By concavity of log and bitlength(m)<=2 log2(m+1), along any sequence with Omega(e)/omega(e)->infinity the lower bound is (1-o(1))Omega(e). No bound on the size or distribution of the exponent primes. This is a density improvement over the preceding fixed multiplicative-factor estimate; the necessary nonleaf count is not the official exception count K. For even e=b u (b dyadic, u odd), the existing ../even-packet-nonleaf-rank-20261211/PROOF.md (9cded4e6ab5af657ee0bf2e2e9768a2412c154ea) already gives R5>=tau(u) via the leading 5-adic coefficient mismatch; no new even-e result claimed.

## 5. Verification and limitations

Executed Python integer/Fraction tests twice with identical results: constants=PASS normalization=79 synthetic_divisors=345420 grouping_keys=7032. The tests verify arithmetic constants, Mobius ratio computations, and dyadic group assignments on synthetic divisor lattices. They are not actual UPN witnesses or a proof of the analytic theorem. No Lean compilation, official checker, submission, or open-node closure. No claim of a uniform upper bound on a,e,L,K,R5, or global finiteness. The anchor restrictions leave cases with few large prime factors or widely separated scales and nonleaf packets. In particular the existing bound R5<=L is not reversed by these results. No assignment/old-fork changes. Primary reference: https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf (p989 page image inspected); original https://www.erdosproblems.com/1052 ; official statement https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1052.lean ; official reduction https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R3.H2.R2.lean .

Reproduction code:

```python
from fractions import Fraction as F
from itertools import product
from math import prod
A=2**44
C=32*A
assert (F(7,5)*30**6*4)**2*3**9 < 10**24
# The logarithmic comparison is affine in the bit length; check intercept at 3 and positive slope.
assert 2*(10**12*(3+3)+3+4)<A*(1+3)
assert 2*(10**12+1)<A
# Explicit prime-power cutoff and rough-part bound; subsequent steps follow by monotonic ratios.
assert 7**18>A*21
assert C*65**2+1<2**62
assert 66**2<2*65**2
assert 19+16*A*57<2**55
# Grouping verification on synthetic divisor lattices, including highly unbalanced multiplicities.
primes=(7,13,19,31)
rows=groups=0
for k in range(1,5):
    for ms in product((1,2,3,5,8),repeat=k):
        qs=primes[:k]; keys=set(); tau=prod(m+1 for m in ms)
        S=sum(m.bit_length() for m in ms)
        assert (2**S)<=tau*tau
        for es in product(*(range(m+1) for m in ms)):
            if not any(es): continue
            cs=[q**j for q,j in zip(qs,es)]
            i=max(range(k),key=lambda i:cs[i]); j=es[i]; s=j.bit_length()-1
            t=qs[i]**(2**s); d=prod(cs)
            assert d%t==0 and t<=d<t**(2*k)
            keys.add((i,s)); rows+=1
        assert len(keys)<=S; groups+=len(keys)
# Direct and independent calculation of normalized cyclotomic ratios.
import sympy as sp
normtests=0
for d in range(7,300,2):
    if d%3==0 or d%5==0: continue
    fac=sp.factorint(d); rad=prod(fac); squarefree=rad==d
    m=min(fac) if squarefree else d//rad
    r=F(1); Q=F(1); phi=int(sp.totient(d)); mu=int(sp.mobius(d))
    for f in sp.divisors(d):
        eps=int(sp.mobius(d//f))
        Q*=F(5**f+1)**eps
        if f!=1:
            if eps: assert f>=m
            r*=F(5**f+1,5**f)**eps
    gamma=F(5,6)**mu
    assert Q.denominator==1 and Q>1
    assert r==gamma*Q/(5**phi)
    assert abs(r-1)<F(5,2*5**m)
    normtests+=1
print(f'constants=PASS normalization={normtests} synthetic_divisors={rows} grouping_keys={groups}')
```
