# Uniform arbitrary-passive nonperfect family by actual singleton independence only

PAPER addendum to the independently audited ComplementaryPencil-NonperfectBridge proof and its SmallerSeed companion. This replaces ONLY the earlier asymptotic CP0694 route for singleton independent tangents. It gives an explicit sufficient T gate and permits arbitrary changes of the passive dimension list and factor count; no fixed-extra or asymptotic theorem is now necessary. The input is solely the prior strict balanced lower ordinary rank theorem for sorted three-factor vector dimensions of minimum 161 from CP0284 (commit 7239926c0fc68b49a6cee424e31526f08dbd4a53, independent source/math audit, frozen integrated classification SHA256 b3e0e5aa492afc816263b8a00c7947d37a10c10f2136f25d69f39e95ac9a716d). That paper-level lower result supplies actual independence at the floor of ambient/affine dimension, hence all smaller ranks by deletion. We use no strict-ceiling FORTYEIGHT assumption, no newer full-ranks result, and no Lean claim here.

## 1. General singleton independence criterion consuming only three physical factors
In the preceding nonperfect B=k+1 split, distinguish one actual extra d and any other passive actual dimensions e_1,...,e_s≥2, empty permitted. Set P0=∏e_i, H0=Σ(e_i−1), P=d P0, H=d−1+H0. Full tangent dimension D=a+k+c+H−1, and singleton affine tangent dimension
    D2=D−k=a+c+d+H0−2.
Assume the exact density relation a k c=pD (already ensured by the nonperfect bridge), and suppose
    d p ≥ D2,
and the actual three-factor format (a,c,d) after sorting is within the CP0284 strict balanced lower scope (minimum≥161 and largest strictly below the product of (other−1)'s, with largest bigger than both other dimensions). No assumptions on passive dimensions/count beyond ≥2, and no need for them to be fixed.

Put b=ceil(d p/k). Since a c d=(d p/k)D,
    a c d−b D2 ≥ d p−D2 ≥0.
The affine dimension of the three-core format is D3=a+c+d−2≤D2, hence b D3≤a c d. CP0284's three-core lower theorem makes b actual generic full core tangents independent. Use the literal physical coordinate-word splitting for the passive factors: put b actual full three-core marks in every one of the P0 words. Their actual full tangent span splits as a direct sum over words; each word receives its own b true three-core tangents and exactly H0 b true simple core radials from those marks in neighboring words differing in one physical passive coordinate. This is the ordinary part of CP0720's physical Hamming composition, not a fusion. For each word the own and neighbor core mark lists are disjoint actual independent variables. Adding generic simple tensors to a proper span contributes one independent dimension because pure tensors span the core. The literal total b D3 + H0 b=b D2 fits the ambient a c d. Thus every word is independent on a common finite intersection of nonempty actual rank opens (no need for independence across words). It follows that P0 b actual full tangent blocks in the physical width-one format (a,c,d,e_i) are independent. But
    P0 b ≥ ceil(P0 d p/k)=ceil(Pp/k),
since the left side is an integer ≥ P0 d p/k. Deleting own full tangent blocks proves independence at both required r2=floor/ceil(Pp/k), without using a general classification in the width-one base or a fixed-extra theorem.

Apply the already proved B=k+1 ordinary nonperfect bridge: width k at r1=Pp true mixed all-q with the actual extras; width one at either r2 now genuinely independent by the argument above. Its r1 incoming simple radials are from a disjoint actual owner block, true generic pure additions. Exact gaps k(r*−r) and D2(r*−r), r*=Pp(k+1)/k, have the common sign at floor and ceil. This proves both adjacent criticals, hence ALL ordinary ranks. We have used only the lower independence theorem on a true three-core format, not a prior all-ranks result at the desired arbitrary-order format.

## 2. Explicit nonperfect family with all passive dimensions varying
Take ANY integer k≥3 and ANY finite actual passive list e_i≥2 such that gcd(k,P0)=1, empty allowed. P0=∏e_i and H0=Σ(e_i−1). The values, lengths, and dimensions of that list may vary without restriction except the displayed coprimality. Choose any integer n≥3 satisfying n≡−H0 mod k. Let integer T meet
    T ≥ max(161, H0+1, k(k+1)+1)
and let integer v satisfy 0≤kv≤(k−2)T−1. Put
    m=(k−1)T, p=k(k−1)T+1, c0=kT+1, c=c0+kv,
    a=np, d=n(kc−p)−c−k+2−H0.
Consider the actual format (a,k+1,c,d,e_1,...,e_s). All previous required active-block gates follow from SmallerSeed: m≥k+2, c−m≥k(k+1)+2, true coordinate/cycle local seed since (p−1)/(k−1)=kT and s_advance=kv with k|p s_advance, then H=0 reserve yields all local a0≥p, including a0=a−1. Actual width-k reserve u=1 has A_base=2p−kc>0, since c≤2(k−1)T. The exact density a k c=pD holds with D=nkc, p≡1 mod k, d≡1 mod k, so k∤Pp by gcd(k,P0)=1. Thus r*=Pp(k+1)/k is genuinely nonintegral.

It remains to verify the new explicit core and width-one gates, avoiding any merely eventual CP0694 claim. The formula
    d=(n−1)(kT+k−1)+(n k²−k)v−H0
gives d≥(n−1)c0/2 using k≥3,n≥3,v≥0,H0≤T−1. Indeed kT+k−1≥c0 and H0<c0/3 while (n−1)≥2. Also c0≤c≤2c0 and c<a=np since p≥(k−1)c0−(k−2)>c0, and d≤a−c−k+2<a since kc−p<p. Thus the largest core dimension is a, strictly larger than c,d. Both c,d≥c0≥161. Moreover
    (c−1)(d−1) ≥ (c0/2)·((n−1)c0/4)
                 =(n−1)c0²/8,
and c0²/p≥T (because p≤(k−1)c0), so after division by a=np the ratio is ≥T/12>1. Consequently a<(c−1)(d−1) strictly, verifying exactly the CP0284 lower regime after sorting c,d.

Finally d p≥(n−1)c0 p/2≥2nk c0≥nk c>D2; the middle inequality follows from p≥6k (T≥161 suffices) and n/(n−1)≤3/2. Hence all singleton independence gates in §1 hold explicitly, including the needed integer ceiling b. No hidden eventual threshold remains. Therefore every such format has BOTH adjacent ordinary ranks expected and every ordinary rank expected.

For any prescribed factor count, arbitrary minimum lower bound and arbitrarily growing passive dimensions, choose k ≥ that bound (or increase k) and passive dimensions ≥ that bound all coprime to k (e.g. 1 modulo k), n≥3 in its congruence, and T from the explicit bound. The actual factor list can change even with k,T,n; no fixed-list qualification remains. This is an exact constructive nonperfect family with arbitrary physical order and minimum dimension, and c can vary across the explicit interval. It is not a theorem for arbitrary parameter formats or arbitrary density; no general AOP/Lean claim.

## 3. Remaining and provenance
The actual lower source CP0284 is a pinned independently audited prior PAPER result, not a new claimed Lean certificate. Only its strict balanced floor independence is used, with exact displayed gate. The primary new work is the complementary pencil geometry in the earlier note and the exact block bridge; this addendum provides uniform actual singleton independence and an explicit arithmetic family. Other nonperfect rank choices and all AOP remain unresolved.

## Exact integer replay
Python 3 exit 0; 1416 exact parameter checks, passive counts 0,1,3,20, includes explicit three-core/room/deletion gates and both block gaps. It checks arithmetic, not geometry. Script SHA256 f68ca223e3fc7e74d02aa00a4a4ea774ce3429259238f6612d9e528b2f3dfa63.

```python
#!/usr/bin/env python3
"""Exact uniform-passive bound and singleton deletion arithmetic."""
from math import gcd, prod
from fractions import Fraction
cases=0
for k in range(3,121):
    for s in [0,1,3,20]:
        extras=tuple((i+1)*k+1 for i in range(s))
        H0=sum(x-1 for x in extras);P0=prod(extras)
        n=3+(-H0-3)%k
        T=max(161,H0+1,k*(k+1)+1)
        m=(k-1)*T;p=m*k+1;c0=k*T+1
        vmax=((k-2)*T-1)//k
        for v in [0,vmax//2,vmax]:
            c=c0+k*v;a=n*p;d=n*(k*c-p)-c-k+2-H0
            P=d*P0;D=a+k+c+d+H0-2;D2=D-k;D3=D2-H0;N0=P*a*c
            assert min(c,d)>=161 and max(c,d)<a<(c-1)*(d-1)
            assert a*k*c==p*D and gcd(P*p,k)==1 and d*p>=D2
            assert (a-1)*k*c-p*(D-2)==2*p-k*c>0
            b=(d*p+k-1)//k
            assert b*D3+H0*b==b*D2<=a*c*d
            r2ceil=(P*p+k-1)//k
            assert P0*b>=r2ceil
            star=Fraction(P*p*(k+1),k);lo=star.numerator//star.denominator
            for r in [lo,lo+1]:
                r2=r-P*p
                assert k*N0-P*p*(D-1)-k*r2==k*(star-r)
                assert N0-r2*D2-P*p==D2*(star-r)
            cases+=1
print(f"PASS: {cases} exact integer cases, passive counts 0,1,3,20; no rank inferred from arithmetic")
```

```
f68ca223e3fc7e74d02aa00a4a4ea774ce3429259238f6612d9e528b2f3dfa63  -
PASS: 1416 exact integer cases, passive counts 0,1,3,20; no rank inferred from arithmetic
```
