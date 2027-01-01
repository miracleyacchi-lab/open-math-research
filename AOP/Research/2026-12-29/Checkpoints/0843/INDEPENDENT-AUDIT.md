# Independent audit: general fixed-room exact gcd quadratic classification

2027-01-01 JST. Original SHA256 6cc9e4fe0dfad4dbbb3f7b28526431ed941f96e2dc3671da9cbac3871e74eef4, 9300 bytes verified exactly. Separately audited multi-group reserve geometry now PASS as well. No tensor rank computation or Lean.

**PASS.** For every fixed m>=4, 1<=δ<=m (n=δ+1), and fixed signed integer R, the exact star-profile arithmetic is impossible iff X²−X+R has no root modulo gcd(m,n); otherwise infinitely many positive actual integer profiles in every fixed feasible compact strict slope box. Combined with the new geometric theorem and eventual |R|<D, all ranks in the resulting actual formats. Not a claim about every existing format.

## Exact congruence and prime-power criterion

A=mn, B=n−mR, D=Ap+B=nd−mR. With e=d−p, direct expansion N−R−De=d(M−D+np−R), so M≡R−np mod D is exactly integrality of h=(M+np−R)/D−1, with s=dh+e. This preserves the actual star counts; using only dM≡R would not be sufficient in general. C=gcd(m,n) divides D, c=1 and a+b=1 mod C, so M=a(1−a) mod C. The necessary congruence is indeed X²−X+R=0 mod C. 2-adic derivative odd; existence iff R even for a positive 2-primary exponent. For odd prime powers complete the square (2a−1)²=1−4R; standard valuation and unit square criterion exact.

## Local residue lifting

Let G=gcd(A,B)>0, C|G. At ℓ^g||G, cannot have ℓ|m, ℓ∤n because B unit. If ℓ∤m but ℓ|n, then g<=vℓ(n) and ℓ^g|R, so a=0 works for every p. Otherwise u,v>=1, k=min(u,v), g>=k; F=a b(a,r,p)(mr+1)−R+np has original root mod ℓ^k for all p,r. If g=k done. If derivative 1−2a unit, take r=0 and ordinary elementary Hensel. If derivative nonunit (odd ℓ), a=1/2 mod ℓ, R=1/4 mod ℓ unit. For unequal u,v, valuation B=min(u,v), contradiction g>k. Thus u=v=k. Keep a fixed representative of root mod ℓ^u. Exact expansion at r=0 has coefficients a b0−R+np, a m(b0−1), −a m², all divisible by ℓ^u. After dividing, mod ℓ polynomial truly affine linear with slope −a²(m/ℓ^u) nonzero, quadratic term gone. Therefore r-Hensel to ℓ^(g−u). This handles the nonunit quadratic derivative without assuming stronger modulus root for the original fixed quadratic. CRT independently at all prime powers obtains a,r residues modG for each p, no p restrictions.

Independent finite check (diagnostic only): m=4..15, n=2..m+1, R=−10..10, all cases with root mod C, p∈{0,1,G−1}, direct search 5,832 profiles PASS. Singular example m=n=21,R=1 at mod9 with fixed a=2 verifies all 441 p residues. The proof is the prime-power Hensel argument, not this finite check.

## PrimeBox no seed needed

gcd(A/G,B/G)=1, choose primes q≡B/G modA/G, excluding finitely many divisors of G,m,n and small primes. p=(Gq−B)/A integer eventually growing, D=Gq. Choose a0(q),r0(q) local residues, impose AP windows a≡a0 modG, c≡1+mr0 modmG. Translation and steps (units modq) can vary; lengths linear positive in q in any small fixed feasible open box. Exact b recovers the common arithmetic sum. Mod q, d=mR/n and np=R−n/m, a+b+c=3−mR/n, hence combined congruence is fixed cubic ac(3−mR/n−a−c)=n/m. No division by R or d occurs; R=0 valid. Prior independently audited absolute irreducibility/discriminant pole, smooth infinity and simple poles of nonzero linear functions establish Bombieri/Weil completion uniformly over AP residues; count |I||J|/q+O(sqrt(q) log²q) after exact prime exclusions. CRT modG and q obtains the full combined congruence modD, not merely room. Positivity and h~Θp² follow in the fixed feasible boxes, and gcd modulus1 is vacuous. No rational-root seed prerequisite. 

Combined with audited multi-group physical geometry (nonempty strict boxes every m,δ) and arbitrary-room opposite critical theorem, this proves infinitely many genuine all-rank 4-factor formats for ALL fixed (m,δ,R) passing the exact gcd test. Fixed room and fixed profile parameters essential to the current asymptotics; no arbitrary integer format claim, no all AOP, no new formalization.
