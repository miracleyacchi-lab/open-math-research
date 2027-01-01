# True all-rank rectangular two-binary families with LINEAR width gaps

2027-01-02 JST. Consumes ARBITRARY-CRITICAL-GATE.md SHA 6e36060a8bfc69cd2c820cbd6517708410b815beaa86cee1dfed368e9f3bd69f and actual PROOF.md. The following exact symbolic integer families extend beyond previous O(sqrt b) gap threshold to linear aspect up to c/b approaching 3. No numerical rank or literature novelty claim.

## General four-branch arithmetic

Choose any q>=1 integer and k>=2 integer, beta in {-1,0}. Let
    b=(q+1)k+beta,  z=b+k,  x=b+k-1.
Require residue x mod q either 0 or q-1 (if q=1 take second branch; both residue0 but different c may each work). Define either
  Branch A: x ≡ q-1 mod q,  c=b+k+floor(x/q) = (q+1)z/q-1;
  Branch B: x ≡ 0 mod q,    c=b+k-1+x/q = (q+1)(z-1)/q.
Both actual c integers by residues, c>b. Claimed both critical tangent ranks exact (some perfect). Natural lower candidate R_L=2b+2k-2=2z-2, upper candidate R_U=2z-1. For actual upper/lower arithmetic let S=b+c+1, N=4bc, sigma=R_U S-N. Direct expansion:

Branch A:
 beta=0: q sigma = 2k(q-1)(q+1), q(sigma-S)=-4k(q+1).
 beta=-1: q sigma=2k q^2+2k q+2k-2q-1>0, q(sigma-S)=-2k q.
Branch B:
 beta=0: q sigma=2k q^2+2k q-2k+1>0, q(sigma-S)=-2(kq+2k-1)<0.
 beta=-1: q sigma=2(q+1)(kq+k-1)>0, q(sigma-S)=0.

Thus 0<=sigma<=S. If strict interior, literal floor R_L and ceil R_U. If sigma=0 (Branch A,beta0,q1), perfect R_U; if sigma=S (Branch B,beta-1), perfect R_L. Rank proof below proves independence at R_L and full at R_U; at perfect R_L independence alone full because R_L S=N, at perfect R_U full alone independent. Thus all actual critical sides covered without needing both tests at same perfect integer.

## Literal lower rank gate

Split R_L with a=e=k-1, source t=b+k-1=x, opposite quotient row r=b-k+1=qk+beta+1>=qk. Thus floor(r/(a+1))>=q. Y width K=c-b-(k-1)=c-b-k+1. By either branch,
    K q >= x=t
(Branch A K=floor(x/q)+1, Branch B K=x/q). Also K>=a (direct x≈(q+2)k). Therefore ARBITRARY-CRITICAL-GATE lower conditions both directions (a=e; K>=a, q capacity, enough true independent last lifts). Actual global lower independent. 

## Literal upper rank gate

Split R_U with a=k-1,e=k. Source a row quotient r=b-k=qk+beta<=qk; q_ceil=ceil(r/k)<=q. K=c-b-k. Opposite source e=k has r'=b-k+1=qk+beta+1<=q(k+1), so q'_ceil<=q; K'=c-b-k+1=K+1. Conditions Kq<=b+k-1=x, K'q<=b+k=z:
- Branch A: K=floor(x/q), x≡q-1 ⇒Kq=x-q+1<=x, (K+1)q=x+1=z.
- Branch B: K=x/q-1 ⇒Kq=x-q<=x, (K+1)q=x<=z.
Both K,K' positive (k>=2) and K>=a,K'>=e, so all source extra labels can be assigned at most1 per group; capacity exact. Source populations b+a,b+e<=min(c,2b), easily from explicit formulas since b>=2k-1,k>=2 and c>=b+k. Thus actual upper full both directions by prior gate. 

Consequently actual tangent rank expected EVERY R for all stated branches, characteristic0 Terracini. No arbitrary projection beyond prior actual proof. 

## Simple infinite linear-aspect subfamily

For every q>=1 and integer h>=2, choose
   b=q(q+1)h, c=(q+2)(q+1)h-1.
This is Branch A with k=q h,beta0 (x≡-1 mod q). Aspect c/b tends 1+2/q, LINEAR gap =2(q+1)h-1. q=1 yields actual PERFECT rank R=6h-1 in (2,2,2h,6h-1), immediately below genuine unbalanced threshold; q>=2 actual nonperfect adjacent ranks. This covers all q symbolic, not just one ray. The other residue branches may give nearby linear bands: if q odd, additional k residues solve r=0 or q-1; if q even, at least appropriate branches from even residues; actual theorem uses only displayed exact conditions. No arbitrary c/b or excluded regions inferred.

No global AOP, numerical rank or Lean.
