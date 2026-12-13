# Virtual unit-run screens and non-Mersenne sibling necessity (2026-12-14 JST)

Paper-level partial research. Original H2 and its R1/R2 children remain open. Starting ledger blob b24aa50614b42966cf256d86081b5e8257057e40 (5953 lines). Targeted prior audit, including odd-order-sibling-traps-20261213 and incomplete-orbit-divisor-removal-20261213. No exhaustive priority audit, no Lean/kernel/official submission. Both e parities and sibling 8|e covered for the results below.

## 1. Local screen
For odd C>=3 let T=ord_C(2), k=ceil(log2 C), y_v=ceil(2^v/C). For 1<=v<k and j>=0,
y_(v+jT)=1+2^v*(2^(jT)-1)/C.
Let q be an odd prime, d=ord_q(2), ell a prime divisor of d, G=<2> in F_q^*, K its subgroup of order ell. If G(1-K)=F_q, C>2^d, and a consecutive interval of H>=(d+4)T positive exponents has only even or prime y_v, then ell|T. Otherwise q does not divide C and K is contained in <2^T>. Since T>=k>d, choose j0>=2 with interval start s<=j0*T+1<=s+2T; all v+jT for v=1..d, j=j0..j0+d-1 lie in the interval. Coverage gives C=2^v(1-2^(jT)) mod q at one pair. Then y is odd, divisible by q and >q, contradiction.

The triples (q,d,ell)=(47,23,23),(59,58,29),(283,94,47) satisfy coverage. Thus C>2^94 and H>=98T imply 31349|T. These are universal statements with no upper cutoff.

## 2. Source exclusions
Exact E=(2^a+1)(5^e+1) prod(p+1)=2^(a+1)5^e prod(p) for distinct ordinary primes outside 2,5. The right side has v3<=1. For odd a, ell|a forces 2^ell+1 to divide 2^a+1. For ell=23,29,47 these source factors are divisible by 3 and by respective integers 2796203,59,165768537521 which are 2 mod3 and not divisible by5. Each supplies an ordinary prime 2 mod3, which supplies another factor3. Impossible. For v2(a)=1, ell|a similarly forces 2^(2ell)+1 to divide 2^a+1. It has respective coprime 2 mod3 divisor pairs, neither divisible by5: (1013,30269),(107367629,536903681),(3761,1053285861662647402200797). Their distinct ordinary prime factors 2 mod3 force 9|LHS. Hence none of 23,29,47 divides a in the low dyadic case, either e parity. All three Mersenne numbers 2^ell-1 are composite, with proper divisors 47,233,2351.

## 3. Forest application and subpower estimate
For any complete binary-source path p_0,...,p_(l-1),p_l=1, p_i+1=2^h_i u_i p_(i+1), Q=2^a+1, A_i=(Q/p_0)prod_(j<i)u_j, D=A_l. Ordinary factors of A_i are other true roots or roots of side subtrees; all simple by E. Its remaining factor is 5^w. Orders of true roots divide 2a and ord_(5^w)(2)=4*5^(w-1) for w>0. A Mersenne prime 2^m-1 has prime exponent m and order exactly m, so cannot carry any of the three ell. Therefore any ell in {23,29,47} missing from a but dividing ord_Ai2 must be supplied by a non-Mersenne side-subtree root. A long plateau in the low dyadic case requires witnesses for all three ell (possibly the same label).

The standard path ceiling intervals can also be derived directly: k_i=a-sum_(j<i)h_j, A_i p_i=2^k_i+d_i with d_0=1, d_(i+1)=(A_i+d_i)/2^h_i, 0<d_i<=A_i, gcd(d_i,A_i)=1. For A_i>1 ceiling at k_i is p_i; for 1<=t<h_i ceiling at k_i-t is (p_i+1)/2^t, even. Consecutive equal coefficients concatenate as genuine pure paths. A_i=1 can only consume O(1) positions, because p_i=2^k_i+1 and h_i=1 for k_i>=2; odd k_i>=3 composite. Q F(path)=2^Hpath D with Hpath=sum h_i and 1<F(path)<2 gives a-Hpath<log2 D. Distinct A_i grow by factor>=3.

Small C has a uniform (finite, not computed) local bound: choose an odd prime r dividing y=1+2*(2^T-1)/C. L=ord_(Cr)2; all phases v=1+T+tL, t>=1, give odd composite y_v divisible by r, so H<=1+T+2L. Maximum over 3<=C<=2^94 is finite. For large C inherit the previous incomplete-orbit theorem min(H,T)=O_eps(C^eps) uniformly for squarefree-outside-5 C on genuine pure paths (Bourgain 2007 p351 Thm2, prior weighted certificate). If some ell missing from a is not supplied by any side-subtree root, the new lemma gives H<98T, hence H<=98 min(H,T). Sum over geometrically increasing A_i, yielding a=O_eps(D^eps) for every eps>0. In particular any number of pure Mersenne side leaves is allowed when at least one ell misses a; includes low dyadic, pure dyadic, odd part with <=2 prime factors. This excludes polynomial D escape in these structural classes, not general escape. Conversely low-dyadic escape D<=a^B requires a plateau H>>a/log a and T=a^o(1); all three ell must be supplied by non-Mersenne side roots. If B<4, the earlier trap theorem also requires a growing Mersenne sibling distinct from these. No absolute a,e,D,L,K bound.

## 4. Exact finite verification (local Python executed twice, identical)
```
q=47, order=23, ell=23, covered=47, odd=2796203, even=(1013,30269), Mersenne_divisor=47
q=59, order=58, ell=29, covered=59, odd=59, even=(107367629,536903681), Mersenne_divisor=233
q=283, order=94, ell=47, covered=283, odd=165768537521, even=(3761,1053285861662647402200797), Mersenne_divisor=2351
forced_order_product 31349
ceiling_identities 2292
```
Reproducible core:
```python
from math import gcd
for q,d,l,x,y,z,m in [(47,23,23,2796203,1013,30269,47),(59,58,29,59,107367629,536903681,233),(283,94,47,165768537521,3761,1053285861662647402200797,2351)]:
    G={pow(2,i,q) for i in range(d)}
    K={pow(2,i*(d//l),q) for i in range(l)}
    assert len(G)==d and pow(2,d,q)==1 and len(K)==l
    assert {g*(1-u)%q for g in G for u in K}==set(range(q))
    assert (2**l+1)%x==0 and x%3==2
    assert (2**(2*l)+1)%y==0 and (2**(2*l)+1)%z==0
    assert gcd(y,z)==1 and y%3==z%3==2 and y%5 and z%5
    assert 1<m<2**l-1 and (2**l-1)%m==0
```
The local finite test included all period residues missing ell, primality checks of q and ell and ceiling identities. This is verification of finite hypotheses, not UPN enumeration. The inherited analytic argument and original Bourgain statement were read, but the previous finite matrix certificate was not independently rerun this turn. No official node closure.
