# High-layer q-adic normalized rigidity and all-layer mismatch obstruction (2026-12-11 JST)

Status M/C/O: paper proof, executed modular arithmetic replays; no Lean or official closure. Shared ledger cf8c2045cb2be85975f9c9df36b09ffc7059eaad read through repeated-successor-rank; exact official R2 blob f05eac5408bcb5dde11eae3ff49ff5b079b1ffc6 reread unchanged. Credit ../all-layer-wieferich-precision-20261211/PROOF.md (ba0fec892e29b9588a52d9ca5e4f9a86a854820b), ../wieferich-matching-leaf-packets-20261211/PROOF.md, ../contaminated-packet-rank34-20261211/PROOF.md and prior all-layer census. Live individual Left to Solve child pages could not be opened in this run; no full archive/lease/priority audit. Main problem still open (https://www.erdosproblems.com/1052, https://lefttosolve.com/p/Erdos1052.erdos_1052).

## 1. Domain and inherited lemmas

Exact single-five balance E, odd e>1, q>=4096 prime dividing e, d=q^j|e, Q_j=Phi_(2q^j)(5). Leaf-only means all distinct ordinary true roots of Q_j are ordinary leaves. Put lambda=log_2 5, u_b=v_q(b^(q-1)-1), ell=lcm(2,ord_q 5). Inherited: q=1 mod6; ord_p(5)=2d, p=2^h-1 (pure h odd prime>=3, h=3 mod4) or p=2*5^w-1 (mixed, w positive even); both kinds present. Define A_j=sum pure(h-1), W_j=sum mixed w, N_j=number of roots, F_j=prod(1+1/p)<2. The exact source and leaf identity give
 A_j+lambda W_j+N_j = lambda*(1-1/q)*q^j + log_2 F_j + eps_j,
 eps_j=log_2((1+5^(-q^j))/(1+5^(-q^(j-1)))) in (-2*5^(-q^(j-1)),0).
Inherited size estimates: 2d<A_j<2.5d, 0<W_j<d/8, N_j<2 sqrt(d) (pure count k satisfies k(k+2)<=sum h<lambda*d, mixed count r<sqrt(d/lambda)/2). Each mixed w<sqrt(d/lambda), and w divisible by ell*q^max(0,j-u5). Pure h-1 divisible by ord_q(2)*q^max(0,j-u2). Inherited window A0<=j<=2u5-A0, A0=min{i>=1:q^i>ell^2 lambda}. Inherited from ba0fec8: B_j=5(q-1)q^(j-1)/6-2W_j has 0<B_j<d, v_q(A_j)-v_q(B_j)=u5-u2 and |u2-u5|<j. These results are paper-level inputs, not fresh Lean verification. The old modular regression was actually rerun in this turn.

## 2. New absolute obstruction on every layer

For j>u5, distinct positive mixed weights are multiples of 2*q^(j-u5). Sum the arithmetic progression below sqrt(d/lambda):
 W_j < q^u5/(4 lambda) + sqrt(d/lambda)/2 < q^u5/8,
using j<=2u5-1, q>=4096, lambda>23/10. Therefore v_q(B_j)=v_q(W_j)<=u5-1. The inherited equality yields u2-u5=v_q(W_j)-v_q(A_j)<=u5-1. For j<=u5 the inherited |u2-u5|<j yields the same upper bound u2<=2u5-1. Thus u2>=2u5 excludes EVERY leaf-only prime-power layer, regardless of j or other forest parameters. Count one distinct nonleaf true root per such layer, without double-counting earlier exclusions.

## 3. New high-precision q-adic normalized equation

For any leaf-only layer j>=max(u2,u5), define integers a_j=A_j/q^(j-u2), w_j=W_j/q^(j-u5). Let L_b=log_q(b^(q-1)) where log_q denotes the standard q-adic logarithm on 1+q Z_q, alpha=L_2/q^u2, beta=L_5/q^u5 (both units); omega=lim_{r->infinity}5^(q^r), c=omega/(1+omega). The limit exists by LTE: adjacent terms have difference of valuation u5+r. Then
  2 alpha a_j + 2 beta w_j == (q-1)c beta q^(u5-1) (mod q^j).   (*)
Proof: each leaf is 2b^z-1 with b^z=1 mod q^j. The log series gives log_q(2b^z-1)==2 log_q(b^z) mod q^(2j) (q odd, nonlinear terms have valuation >=2j). Multiplying by q-1 makes the right side 2z L_b. Add over true roots. Put x=5^(q^(j-1)); x-omega has valuation >=u5+j-1>=j. Also x^(q-1)-1==q^(j-1)L_5 mod q^(2j). Since Q_j-1=x(x^(q-1)-1)/(x+1), log_q Q_j == c q^(j-1)L_5 mod q^(2j). Substitute and divide by q^j to obtain (*). No assumption of equal u_b and no archimedean approximate matching of q-adic logs. This differs from earlier linearization modulo q^(u+max(u,j)).

## 4. New exact high-layer rigidity

Suppose j>=u2+u5 is leaf-only. The window forces u5>=u2+1, and j>u5. The source identity and section 2 give
 0 < lambda*(q-1)*q^(u2-1) - a_j
   < (lambda/8)*q^(u2+u5-j) + 2*q^(u2-j/2) + 2*q^(u2-j)*5^(-q^(j-1)) < 1.
Positivity holds because N_j>=2, log_2 F_j<1. Last inequality follows from lambda<5/2, u5>=u2+1, q>=4096. Thus ALL high leaf-only layers share the SAME integer a*=floor(lambda*(q-1)*q^(u2-1)). This floor is computable by certified log intervals (irrationality of lambda ensures termination).

Likewise w_j<q^(2u5-j)/8. Equation (*) determines w_j uniquely modulo q^j since 2 beta is a unit. Reduce (*) at j0=u2+u5: all high layers have a_j=a*, and all w_j are strictly less than q^j0, so all share ONE integer w*=the least nonnegative residue of ((q-1)c beta q^(u5-1)-2 alpha a*)/(2 beta) modulo q^j0. It must be positive, a multiple of ell, and <q^(2u5-j)/8. If no such residue exists at j0, every high layer is excluded. This uses finite modular exponentiation and a certified floor, not factoring Q_j. To compute c mod q^j0 one may take omega=5^(q^j0) mod q^j0; log_q series truncated at 2N with arithmetic mod q^(N+v_q(term index)) gives log mod q^N.

## 5. New high-layer root-count scaling and exclusion

Let j<k be high leaf-only layers and g=k-j. By section 4,
 A_k=q^g A_j, W_k=q^g W_j.
In the source identity, let E_i=log_2 F_i+eps_i; hence N_k-q^g N_j=E_k-q^g E_j. Put M2=q^(j-u2), M5=q^(j-u5). Distinct pure h-1 are positive multiples of M2, distinct mixed w positive even multiples of M5. Geometric tails give log_2 F_j<4(2^-M2+5^(-2M5)), |eps_j|<2*5^(-q^(j-1)). As j>=u2+u5, M2>=q^u5=:T, M5>=q, q^(j-1)>=T. Also q^g<=T<=5^(q-1), the last by definition of u5. Thus q^g |E_j| < 4*T*2^-T+4*5^(-q-1)+2*T*5^-T < 1/4 for q>=4096, and |E_k|<1/4 by the same estimate. The integer difference vanishes:
  N_k=q^(k-j) N_j.
For the pure count s at layer k, s(s+1)/2<=a*<2.5 q^u2. For the mixed count r, r(r+1)<=w*<q^(2u5-k)/8. Consequently
 q^g <= N_k < sqrt(5 q^u2) + sqrt(q^(2u5-k)/8).
If 2g>max(u2,2u5-k), the right side is <(sqrt(5)+1/sqrt(8))*q^(g-1/2)<q^g, contradiction. Therefore
  2(k-j)<=max(u2,2u5-k).
In particular u2=1 and k=2u5-1 or 2u5-2 implies no earlier high layer can be leaf-only. This excludes simultaneous layers and not every layer individually; no absolute upper bound on e/a/L/K claimed.

## 6. Exact check of six listed odd base-5 Wieferich primes

Source: Keith Conrad, Wieferich primes, Table 1, https://kconrad.math.uconn.edu/blurbs/ugradnumthy/wieferich-primes.pdf. This is a finite published list, not an assertion of completeness as of today. All six have (u2,u5)=(1,2), checked by exact modular powers and two independent order/primality routines (SymPy and full trial factorization). The results:
 q=20771, ord2=20770, ord5=10385: q=5 mod6
 q=40487, ord2=20243, ord5=40486: q=5 mod6
 q=53471161, ord2=5347116, ord5=13367790: 4|ord2, impossible pure h=3 mod4, ord2|h-1
 q=1645333507, ord2=548444502, ord5=q-1: q^2<ell^2 lambda -> A0>=3>u5
 q=6692367337, ord2=278848639, ord5=q-1: same
 q=188748146801, ord2=47187036700, ord5=11796759175: q=5 mod6.
First three already covered by <=2e8 census, no duplicate novelty; other three individually handled, not a new contiguous prime scan. q=5 mod6 cannot divide odd e at all, whereas the order/window tests only force nonleaf roots.

## 7. Executed regression and reproduction

Local Python / SymPy replay executed twice with identical results: old congruence 6120 rows, 102 packets, 1020 products; new logarithm congruence 3760 rows, 94 packets, 940 products. No synthetic test claimed as an actual leaf-only packet or UPN. Compact reproducer below checks the new congruence and exact orders (old congruence reproduced using the predecessor report's code enlarged to qs below).

```python
from math import prod, lcm
from sympy import factorint, isprime
qs=[7,13,19,31,37,61,73,97,1093,3511,20771,40487,65537,53471161,1645333507,6692367337,188748146801]
def order(b,q):
    r=q-1
    for p in factorint(r):
        while r%p==0 and pow(b,r//p,q)==1:r//=p
    return r
def u(b,q):
    k=1
    while pow(b,q-1,q**(k+1))==1:k+=1
    return k
def logmod(x,q,N):
    M=q**N
    y=x%M-1
    assert y%q==0
    ans=0
    for n in range(1,2*N):
        v=0;k=n
        while k%q==0:k//=q;v+=1
        term=pow(y,n,q**(N+v))//q**v
        ans=(ans+(-1)**(n-1)*term*pow(k,-1,M))%M
    return ans
rows=packets=products=0
for q in qs:
    assert isprime(q)
    us={b:u(b,q) for b in (2,5)}
    for j in range(max(us.values()),7):
        N=2*j;M=q**N
        L={b:logmod(pow(b,q-1,M),q,N) for b in (2,5)}
        x=pow(5,q**(j-1),M)
        Q=(pow(x,q,M)+1)*pow(x+1,-1,M)%M
        omega=pow(5,q**N,M);c=omega*pow(1+omega,-1,M)%M
        assert (logmod(Q,q,N)-c*q**(j-1)*L[5])%M==0
        packets+=1;vals=[]
        for b in (2,5):
            step=order(b,q)*q**(j-us[b])
            for t in range(1,21):
                z=step*t;p=(2*pow(b,z,M)-1)%M
                assert ((q-1)*logmod(p,q,N)-2*z*L[b])%M==0
                rows+=1;vals.append((b,z,p))
        for i in range(10):
            group=vals[i:i+5]+vals[-i-5:len(vals)-i if i else len(vals)]
            Qp=prod(p for _,_,p in group)%M
            A=sum(z for b,z,_ in group if b==2)
            W=sum(z for b,z,_ in group if b==5)
            assert ((q-1)*logmod(Qp,q,N)-2*A*L[2]-2*W*L[5])%M==0
            products+=1
print(rows,packets,products)
for q in [20771,40487,53471161,1645333507,6692367337,188748146801]:
    assert (u(2,q),u(5,q))==(1,2)
    o2,o5=order(2,q),order(5,q)
    assert q%6!=1 or o2%4==0 or 10*q*q<=23*lcm(2,o5)**2
    print(q,o2,o5)
```
The complete local combined replay additionally verified the old congruences; no actual Lean/kernel/axiom/official checker execution. No official submission. Both official e parities retained, but new results concern odd e only. New single small report, no active Lean import changes or binaries/caches; historical massive ledger not rewritten to avoid concurrent append conflict. Exact storage size checked on new text; actual checkout storage-guard script not run. Universal bounds and original problem remain open.
