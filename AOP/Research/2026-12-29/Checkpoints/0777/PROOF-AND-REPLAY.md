# Off-density physical block bridge, with nonzero signed mismatch and no prior ordinary-rank source

PAPER extension of the exact complementary-pencil true mixed all-q theorem, its coordinate/cycle seed addendum, and the actual block-direct-sum argument. No strict three-factor classification, CP0694, or earlier ordinary-rank theorem is required in the explicit construction below. All dimensions are vector dimensions; all full tangents and mixed B-fibers use original actual physical factors. No Lean or H3 change. The general bridge is a sufficient reduction at arbitrary signed mismatch, not an assertion all formats satisfy it.

## 1. General signed-mismatch bridge
Consider actual dimensions (a,b,c,d_1,...,d_l), b=S k+1, S≥1, k≥2, P=∏d_j, H=Σ(d_j−1), L=a+c+H−2, D=L+b, D2=L+1, N0=P a c. Let integer p≥1, and define the EXACT signed density mismatch and rational fractional residue
    Δ=a k c−pD, f0={Pp/k},
where braces denote the fractional part in [0,1). Assume
    0 ≤ f0+P Δ/k ≤ 1.                           (B)
Assume the actual width-k format (a,k,c,d_j) has true mixed all-q at r1=Pp. Assume the physical singleton (a,c,d_j) has true independent ordinary tangent sums at BOTH r2=floor(Pp/k),ceil(Pp/k). These are exact inputs, not conclusions of this arithmetic alone.

Then the full actual b=Sk+1 format has every ordinary rank expected. In particular if Δ≠0 under (B), the critical is nonperfect and BOTH adjacent ordinary ranks are covered. Proof: the real critical is
    r* = b N0/D = S Pp + Pp/k + Δ P b/(kD).
Write u0=floor(Pp/k), C=f0+PΔ/k and x=f0+Δ P b/(kD). Since 0<b/D<1, x is a convex combination of f0 and C, with both coefficients strictly positive. If Δ≠0 then f0≠C, so x lies strictly in (0,1) (also f0<1, C≤1). Thus the actual lower/upper r are S Pp+u0 and S Pp+u0+1. If Δ=0, x=f0; for f0=0 the one perfect r=S Pp+u0 suffices, otherwise use both adjacent counts as before. No wrap or approximate rounding assumption is made.

Split B into S true physical k-dimensional subspaces and a complementary singleton. In each active k-block put r1=Pp own marks, and in the singleton put r2=r−S Pp, one of the two assumed independent counts. Other physical labels of every mark are independently variable actual pure factors. Each k-block receives its own literal ordinary full tangents and exactly r−r1 literal B-full fibers from all other blocks via their B-arms, hence dimension min(kN0,r1(L+k)+k(r−r1)) by true mixed all-q. The singleton receives its own actual independent ordinary tangents and S Pp additional actual simple pure radials from all active blocks, giving min(N0,r2D2+S Pp) because genuine simple pure tensors span the ambient and generic ones keep increasing rank until full. For each fixed component the own and foreign lists are independent actual variables; their rank opens are on a common irreducible mark parameter product, so intersect simultaneously. The original full tangent span is exactly the direct sum of these components: the varied physical B direction alone gives cross-block fibers, while varying any other factor stays in the owning B-block. No synthetic simultaneous two-factor arm is used.

At lower r=S Pp+u0, each active component gap is
    g_k=kN0−r1(L+k)−k(r−r1)
       = kN0−Pp L−kr
       = Pp +PΔ−k u0
       = k C.
The singleton gap is
    g_1=N0−u0 D2−S Pp
       =(L+1)f0 +PΔ/k
       = L f0+C.
They are both nonnegative by (B). At the upper r one greater, gaps become k(C−1), L(f0−1)+(C−1), both nonpositive by (B). If Δ=0 and f0=0 the lower gaps are zero and give actual perfect rank directly. Thus both adjacent actual ranks are expected, so deletion/adding full tangent blocks proves every ordinary rank. Notice (B) permits nonzero density mismatch, in either sign. This is NOT the earlier assumption akc=pD; here the small signed mismatch is measured explicitly and no mixed-sign deficit is treated as resolved.

## 2. An elementary actual singleton independence lemma
For any physical extras d_1,...,d_l with product P≥2, actual ordinary full tangents on (a,c,d_j) are independent at every integer 0≤r≤min(a,c), with no restriction on the number or sizes of actual extra axes. For r>0 take each mark at row A coordinate e_i and C coordinate f_i, for distinct i=1,...,r, and choose actual pure extra products z_i (from the original factors) pairwise linearly independent. This is possible on a nonempty open because the extra Segre has at least two true pure products spanning distinct lines, and infinitely many pure lines over C. For no extras P=1 do not use this lemma.

Decompose into actual A×C coordinate cells, with full physical extra tensor product ambient in each cell. A-arm of mark i gives line span(z_i) in all column-i cells; C-arm of mark j gives line span(z_j) in all row-j cells. At each off-diagonal cell influenced by both they come from two distinct marks and are independent by pairwise nonproportional z_i,z_j. At off-diagonal cells influenced by one there is exactly one such line. At diagonal cell (i,i), all extra-direction arms give the true full affine tangent to the actual extra Segre at z_i (dimension H+1), which already includes its own radial. Summing these actual independent contributions over cells gives exactly
    r(a−1)+r(c−1)+r(H+1)=rD2.
This is a literal true tangent witness, not an aggregate-vector arm: all extra directions are actual original extra factors, tangent dimension H+1 is their original sum. A nonzero maximal minor yields generic independence. The case r=0 is empty. Thus the singleton condition in §1 is automatic if P≥2 and ceil(Pp/k)≤min(a,c).

## 3. Explicit nonzero-mismatch family for arbitrary actual extra list and arbitrary signed Δ
Fix ANY nonempty finite list of actual d_j≥2 (so P≥2), and ANY nonzero integer Δ. Choose a prime k>2P|Δ|+2 (in particular k>P, and k≥3). Pick 1≤κ<k so that
    Pκ ≡ floor(k/2) mod k;
possible because k prime not dividing P. Then for p≡κ mod k we have f0=floor(k/2)/k and 0<f0+PΔ/k<1 by this strict chosen lower bound on k (we may choose k arbitrarily large of this type). Thus (B) is genuinely satisfied with Δ≠0, and k∤p.

Choose m≥k+κ+1, m≡1−κ mod(k−1), and put p=mk+κ, c0=(p−1)/(k−1)+1, an integer. These conditions imply gcd(k,p)=1. Choose actual c arbitrarily large satisfying
    c≡c0 mod k,  c≡1 mod p,
    c≥max(c0,m+k(k+κ)+2,ceil(Pp/k)).
The two congruences coexist by gcd(k,p)=1. Then v=(c−c0)/k≥0 integer. The coordinate/cycle local seed theorem from SmallerSeed applies at (p,k,c): s=c−1−(p−1)/(k−1)=kv, so k|p s. Together with the actual complementary-pencil reserve theorem for H=0 (base room pE≥0, E=s(k−1)), this supplies true local mixed all-q at p on EVERY (a0,k,c) with a0≥p. Both those earlier lemmas have genuine explicit proofs; no general mixed or ordinary rank seed is hypothesized here.

Now choose a arbitrarily large satisfying the compatible congruences
    k a ≡ Δ mod p,
    a ≡ −Δ κ^{-1}−c−H+1 mod k,
where κ^{-1} is the inverse modulo k. The first has a unique residue since k,p coprime; CRT applies to the two moduli. Since c≡1 mod p, it follows D=(a k c−Δ)/p is an integer. Reducing pD=akc−Δ modulo k gives D≡−Δ κ^{-1} mod k. Define the genuine physical B dimension
    b=D−a−c−H+2.
The congruence on a ensures b≡1 mod k. Choose a further above the explicitly computable bound
    a ≥ max(p+1,ceil(Pp/k),
            ceil([p(k+c+H−1)+Δ]/(kc−p)),
            ceil([kc+p(k+c+H−3)]/(kc−p))),
where kc−p>0 from c≥m+k(k+κ)+2. Hence b≥k+1 (write b=S k+1 with integer S≥1), and the actual width-k room for a0=a−1,u=1 and the given extras is nonnegative:
    A_base = (a−1)kc−p((a−1)+k+c+H−2)
           = (kc−p)a−kc−p(k+c+H−3) ≥0.
Equivalently A_base=Δ+(b−k+1)p−kc. The local seed holds at a−1≥p, so the complementary-pencil theorem applies to the actual width-k block at r1=Pp for ALL q. The singleton's ordinary counts floor/ceil(Pp/k) are ≤min(a,c), so apply §2. Now §1 completes the actual lower and upper criticals of the full physical format (a,b,c,d_j); because Δ≠0 it is a true nonperfect format. Every rank expected. This consumes no prior ordinary-rank theorem, only the directly proved pencil/coordinate/cycle lemmas and the elementary two-coordinate pure tangent witness.

For each chosen extra list and signed nonzero Δ, there are infinitely many choices of k, m, c, a under these exact congruences/bounds. All variable dimensions a,b,c,k can grow; actual passive dims and factor count may change completely (only product/sum enter the explicit finite arithmetic, no fixed-list asymptotics). For arbitrary minimum lower bound take every chosen d_j at least that bound as well. This design is genuinely off the exact local density condition of the earlier bridge, and the number S of active B-blocks can grow with a and c. It is still a constructed arithmetic family with (B), not a proof that arbitrary formats permit such a decomposition, nor a general all-AOP claim.

## Residuals
Formats/densities not admitting the mixed block/independence/capacity hypotheses, especially larger unmatched density remainders for arbitrary B; true transfers across mixed-sign slices for arbitrary actual core ranks; full AOP and Leanization. All previous exact family proofs remain unchanged.

## Exact arithmetic replay
Python 3 CRT arithmetic sanity check, both mismatch signs and both critical gap identities, not a replacement for the physical proof. Exit 0. Script SHA256 528c3498d7b819146cba5f0bc645b5f81cff4b9f26a8d247249fd3e4447ab5b8.

```python
#!/usr/bin/env python3
"""Exact arithmetic replay for signed nonzero mismatch block families."""
from math import prod, isqrt, gcd
from fractions import Fraction
def prime_above(x):
    k=x+1
    while any(k%d==0 for d in range(2,isqrt(k)+1)):k+=1
    return k
def ceildiv(x,y):return -(-x//y)
def crt(x,m,y,n):
    assert gcd(m,n)==1
    return (x+m*((y-x)*pow(m,-1,n)%n))%(m*n)
def lift(x,mod,lo):return x+mod*max(0,ceildiv(lo-x,mod))
cases=0
for extras in [(2,),(2,3),(3,5),(2,2,3),(5,7),(2,3,5,7)]:
  P=prod(extras); H=sum(d-1 for d in extras)
  for Delta in [-7,-3,-1,1,3,7]:
    k=prime_above(2*P*abs(Delta)+2)
    kap=(k//2)*pow(P,-1,k)%k
    m=lift((1-kap)%(k-1),k-1,k+kap+1)
    p=m*k+kap;c0=(p-1)//(k-1)+1
    assert (p-1)%(k-1)==0 and 1<=kap<k and gcd(k,p)==1
    c=lift(crt(c0,k,1,p),k*p,max(c0,m+k*(k+kap)+2,ceildiv(P*p,k)))
    assert c>=m+k*(k+kap)+2 and c>=ceildiv(P*p,k)
    assert (c-c0)%k==0 and c%p==1 and p*(c-c0)%k==0
    A=k*c-p
    lo=max(p+1,ceildiv(P*p,k),ceildiv(p*(k+c+H-1)+Delta,A),ceildiv(k*c+p*(k+c+H-3),A))
    a=lift(crt(Delta*pow(k,-1,p)%p,p,(-Delta*pow(kap,-1,k)-c-H+1)%k,k),k*p,lo)
    D=(a*k*c-Delta)//p
    b=D-a-c-H+2;S=(b-1)//k;L=a+c+H-2;D2=L+1
    assert b>=k+1 and b==S*k+1 and D==L+b
    assert a*k*c-p*D==Delta
    assert (a-1)*k*c-p*(a+k+c+H-3)>=0
    assert min(a,c)>=ceildiv(P*p,k)
    N0=P*a*c;r1=P*p;f0=Fraction(P*p%k,k);C=f0+Fraction(P*Delta,k)
    assert 0<C<1
    star=Fraction(b*N0,D);rlo=star.numerator//star.denominator
    assert star.denominator>1 and rlo==S*r1+P*p//k
    for i in [0,1]:
        r=rlo+i;r2=r-S*r1
        assert k*N0-r1*(L+k)-k*(r-r1)==k*(C-i)
        assert N0-r2*D2-S*r1==L*(f0-i)+(C-i)
    cases+=1
print(f"PASS: {cases} exact CRT families, both mismatch signs, all two-gap identities")
```

```
528c3498d7b819146cba5f0bc645b5f81cff4b9f26a8d247249fd3e4447ab5b8  -
PASS: 36 exact CRT families, both mismatch signs, all two-gap identities
```
