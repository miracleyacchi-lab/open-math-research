# Mechanical arithmetic family generator and open slope gate for physical Hom-star theorem
Proposed mathematical result for independent audit, 2027-01-01. Reuses the general m,δ physical star theorem and does not re-prove the accepted earlier families. The aim is to describe an actual infinite parameter region and give multiple independent arithmetic families satisfying the SAME geometric gate, not simply isolated examples. This does not settle all parameter choices, nor the skew R−1 example whose arithmetic fails this star profile outright.

## 1. Exact integer arithmetic reduction
Fix integers m≥4, 1≤δ≤m, signed room R∈{-1,0,1}. Use positive integer p,r, and choose a,b≥2 with
    d=m p+1, c=m r+1,
    g0=pδ−r−R≥2, a+b=m g0+δ+2.
Then L0=a+b−2=m g0+δ, L=L0+c−1=m(pδ−R)+δ, g=g0+r=pδ−R, q=L−g,
    D=d+L=(δ+1)(mp+1)−mR.
Fix M=abc,N=dM. True room-R critical candidate s=(N−R)/D.

### R=±1
Necessary and sufficient integer candidate condition is D | (N−R), with s positive. Then gcd(d,L)=1 because dH−Ls=R for H=M−s. Since d g=p L−R, we get H≡−g mod L. Consequently h=(H+g)/L−1 is integer, and substituting back gives s=d h+(m−1)p+1. Thus the entire exact star arithmetic profile automatically follows from room divisibility and positive h; no additional hidden congruence. Geometry gates still additional.

For fixed p,r, write S_ab=m(pδ−r−R)+δ+2 and b=S_ab−a. Then exact room condition is
    a(S_ab−a) c d ≡ R (mod D).
Since R=±1, c,d,a,b must be units modulo D (d is already a unit as gcd(d,D)=gcd(d,mR)=1). For c unit let v=R(cd)^{-1} mod D. Solve
    a²−S_ab a+v≡0 (mod D).
If D odd this is equivalent to discriminant S_ab²−4v a square modulo D, with a=(S_ab±root)/2. For even D the exact integer version is
    x²≡S_ab²−4v (mod 4D), x≡S_ab (mod2), a=(S_ab+x)/2,
checking a,b positive and any subsequent gate. This follows by multiplying the quadratic by4; v any integer representative works modulo4D. This gives a mechanical modular enumeration of all a,b for each p,r, not a promise of a solution.

### R=0
D=(δ+1)d, s=abc/(δ+1). N divisibility alone is not enough for the specific star grouping because gcd(d,L)=d. The EXACT extra condition is
    abc ≡ (δ+1)((m−1)p+1) (mod D).
Indeed this ensures δ+1 | abc and s≡(m−1)p+1 mod d, so h=(s−(m−1)p−1)/d integral. Substituting gives H=hL+q (since L=δ d and g=pδ). Conversely star counts imply this congruence. For R=0 one should use this combined congruence, not a unit quadratic inverse if not available.

If these conditions and the earlier physical gate hold, that exact critical rank is nondefective. R=+1 spans upon one extra pure point; R=−1 gives lower-critical independence by deleting a point participating in the unique tangent relation; R=0 perfect. Thus all ranks for such formats are then covered.

## 2. Universal rational affine-line generator
For R∈{-1,0,1} define rational point
    p_*=(mR−δ−1)/(m(δ+1)), d_*=mp_*+1=mR/(δ+1).
The linear polynomial D(p) vanishes at p_*. Choose any rational triple (A_*,B_*,C_*) satisfying
    A_*+B_*+C_*=3−d_*,
    A_* B_* C_*=(δ+1)/m.
These are rational algebraic conditions; roots need not be positive at this unphysical parameter. Also choose one exact INTEGER seed p_0,r_0,a_0,b_0 satisfying Section 1 room/star conditions with p_0≠p_*, and c_0=m r_0+1,d_0=m p_0+1. Interpolate a,b,c as affine functions of p along the unique lines through (p_*,A_*,B_*,C_*) and (p_0,a_0,b_0,c_0), d=m p+1 and r=(c−1)/m.

Sum of the four dimensions is exactly D(p)+3 as this holds at both interpolation points. Hence a+b=m(pδ−r−R)+δ+2 along the whole line. If R=±1, the polynomial N(p)−R vanishes at p_* (product of root triple times d_* equals R), so D(p) divides it in Q[p]. The critical s is rational polynomial degree≤3; h=(H+g)/L−1 is a priori rational but for EVERY integral point on this line at which s is integer it is integral by Section1. For stronger explicit progression, prove h polynomial as well: L(p)=D(p)−d(p) has root at p_# with D=d. The formula
    h=[(N−R)−D((m−1)p+1)]/(dD)
has numerator polynomial and vanishes at roots of d and D. At d=0, D=−mR≠0, p=−1/m, (m−1)p+1=1/m, numerator −R−(−mR)/m=0. At D=0, N−R=0. The two linear factors distinct if R≠0, so h rational polynomial degree≤2. This agrees with exact arithmetic. For R=0, h is polynomial because numerator abc−(δ+1)((m−1)p+1) vanishes at p_*=−1/m, precisely by the same triple product condition, and denominator (δ+1)d linear. Thus both s and h rational polynomials.

Choose positive T clearing denominators of interpolation slopes in p, so p=p_0+T t gives INTEGER p,r,a,b,c,d for integer t. Both s(t),h(t) rational polynomials with integer constants at t=0 (seed condition). Let P be any common multiple of denominators of all nonconstant coefficients of both. For t divisible by P all s,h integral. Thus a purely rational-root + finite integer seed mechanism generates an infinite arithmetic progression of exact critical profiles, unless positivity/gates eventually fail. No division/congruence guessed for arbitrary t. Seed and root choices may vary; proof covers any choices satisfying the subsequent open slope inequalities. Existence of rational roots or seeds is a genuine arithmetic problem, not asserted for every m,δ,R.

## 3. Open, checkable asymptotic geometric gate (continuum in slopes)
Write limiting positive rational slopes relative to p:
    x=a/p, y=b/p, z=r/p in the p→∞ leading sense,
    x+y=m(δ−z), c/p=mz, d/p=m.
Choose reserve cardinal ρ=r (no extra reserved coords). Require STRICT z>δ−z>0 and x,y>z. Thus g0=pδ−r−R positive and <r eventually, nonreserved sizes slope n_A=x−z,n_B=y−z positive. Define
    η=xy/(δ+1),  Θ=zη.
From s≈M/(δ+1), H≈δ M/(δ+1), L≈mδ p, it follows h=Θ p²+O(p), and if h distributed as evenly as possible among r blocks, every h_b=η p+O(1) (uniform error bounded for affine family). This uses exact polynomial arithmetic in Section2.

The following strict inequalities are sufficient for ALL integer gates of the earlier general physical theorem for sufficiently large p:
1. Own matching intervals strictly nonempty:
    max(0,η−n_B)<min(η/2,z),
    max(0,η−n_A)<min(η/2,z).
   Indeed A/B-type counts per block ≈η p/2, choose integer x_b,y_b near any interior rational targets. The omitted O(1) conditions (two j,j′ matches, −1 counts etc.) then hold uniformly. This is exactly asymptotic of the necessary/sufficient coordinate matching profile in the theorem, not claiming that physical geometry outside this profile is impossible.
2. Define exclusive guaranteed leading capacities per type
    A2=min(Θ/2, n_A z/2), B2=min(Θ/2,n_B z/2).
   Require Z2=Θ−A2−B2 < n_A n_B/2.
   Actual 2×2 pair counts scale as n_A p/2,n_B p/2,z p/2; matching losses and label own exclusions O(p), hence exclusive usable capacities A2p²+O(p), B2 p²+O(p). Shared capacity T_S exactly ≥ n_A n_B p²/4+O(p), 2T_S frames. Strict remaining inequality ensures all outside aux fit for sufficiently large p. Other-slot simple residual leading ≥(m−2)n_A n_B -m Z2 >0 because m≥4 and strict Z2<n_A n_B/2. Hence m h_b=O(p) simple labels fit. This is a real tile proof bound, not an arbitrary matrix density heuristic.
3. C0 conservative filling:
    max(0,Θ−n_A n_B)<Θ/2.
   The retained H0=h+q0 has leading Θp², all forced special/star/f support O(p), allowed ab−r² capacity leading xy−z². Condition2 already implies Θ<(xy−z²)/2<xy−z² (A2≤n_A z/2, B2≤n_B z/2), so enough eligible cells. Exclusive retained leading max(0,Θ−n_A n_B), each type pop≈Θp²/2; O(p) reserved-index exclusions and f-support jobs harmless by strict condition3. This is conservative (could distribute exclusive load between types more sharply).

Remaining neutral gates automatic eventually: s_b=mab−m h−(a+b−3)h_b−(m−1) has p² coefficient
    mxy−m zη−(x+y)η = mxy/(δ+1)>0.
Every local ordinary-label and protected-cell count is O(p); row neutral n_last nonnegative by actual matching h_b−1≤b−1. n_A,n_B→∞ allow fixed star centers and j,j′. Thus strict rational slope region is an open geometric capacity region on x+y=m(δ−z), and any arithmetic affine-line with slopes therein is eventually solved by the earlier audited physical gate. Every exact finite congruence member can also be checked directly by integer gates for earlier onset.

If symmetry x=y=X=z u is desired, these leading inequalities simplify with z=δ/(1+2u/m), 1<u<m/2, and F=(η/z)=u² δ/((δ+1)(1+2u/m)): matching F<u and F<2(u−1), auxiliary F<(u²−1)/2, C0 F<2(u−1)². This exhibits easily testable open intervals for several (m,δ), but symmetry is not required. Boundary equality not sufficient for eventual theorem (may require sharper finite capacities). Failure of slope gate does not imply defective tensors.

## 4. FIVE additional explicit affine-line families, beyond the previously recorded m5δ3 and uniform m6
All below verified by exact symbolic polynomial division and rational gate checks. Parameter t is integer ≥1000 divisible by the specified step P. Each family satisfies the earlier complete physical star theorem with ρ=r by the exact interval verifier in §5, not just limiting heuristics. All five close every ordinary rank via R∈{-1,0,1} argument. Distinct labelled configurations, no generic arbitrary matrix replacement. For R±1, "blocked" below means all first same-sign splits blocked by every width ≤D/2; R0 not described by that argument.

### Perfect m4,δ2,R0
    p=74t+46, r=75t+47,
    (a,b,c,d)=(132t+83,160t+101,300t+189,296t+185).
    D=888t+555.
    s=2112000t³+3991760t²+2514856t+528129.
    h=(264000t²+333970t)/37+2854.
    P=37, g0=73t+45.
Root triple (A_*,B_*,C_*)=(1/2,1,3/2), p_*=-1/4. Exact seed t=0. Slopes x=66/37,y=80/37,z=75/74. Strict matching margins 1385/2738, 349/2738; shared aux margin45315/405224; C0 exclusive-type margin47265/202612. Perfect rank; all-rank consequence as in general theorem.

### Upper m5,δ1,R−1 (all axes blocked)
    p=1191t+39, r=646t+21,
    (a,b,c,d)=(1351t+45,1374t+53,3230t+106,5955t+196).
    D=11910t+397.
    s=2997882510t³+(124109449264t²+4301060528t)/397+124813.
    h=(199858834t²+14263160t)/397+636.
    P=397, g0=545t+19.
Root triple (-1/30,36/5,-5/3), p_*=(-5−2)/(5·2)=−7/10. Seed t=0. Slopes x=1351/1191,y=458/397,z=646/1191. Strict matching margins 89551/315218,250391/945654; shared aux margin9530481/62570773; C0 margin99929417/563136957. Upper-critical spans, unique dependency deleted for lower.

### Lower m5,δ2,R+1 (all axes blocked)
    p=1390t+65, r=1484t+69,
    (a,b,c,d)=(2955t+137,3525t+167,7420t+346,6950t+326).
    D=20850t+973.
    s=25763167500t³+(503530400600t²+23599270570t)/139+2652271.
    h=(515263350t²+48281230t)/139+8135.
    P=139, g0=1296t+60.
Root triple (-9/10,5/2,-4/15), p_*=(5−3)/(5·3)=2/15. Seed t=0. Slopes x=591/278,y=705/278,z=742/695. Strict matching margins440371/772840,123451/772840; shared aux margin111235841/537123800; C0 margin79844777/134280950. Lower-critical independent.

### Upper m5,δ2,R−1 (all axes blocked)
    p=1126t+37, r=1191t+39,
    (a,b,c,d)=(2461t+82,2844t+102,5955t+196,5630t+186).
    D=16890t+563.
    s=13893181740t³+(796283101104t²+26999273370t)/563+541595.
    h=(1389318174t²+95536398t)/563+2911.
    P=563, g0=1061t+36.
Root triple (-1/30,36/5,-5/2), p_*=(-5−3)/(5·3)=−8/15. Seed t=0. Slopes x=2461/1126,y=1422/563,z=1191/1126. Strict matching margins173691/316969,131753/633938; shared aux margin363243141/1427628376; C0 margin487252443/713814188. Upper-critical spans.

### Lower m9,δ1,R+1 (not all-axis blocked, but larger path width)
    p=25t+49, r=15t+29,
    (a,b,c,d)=(42t+82,48t+92,135t+262,225t+442).
    D=450t+875.
    s=136080t³+3966588t²/5+38538498t/25+998429.
    h=3024t²/5+58444t/25+2258.
    P=25, g0=10t+19.
Root triple (1/3,-4/3,-1/2), p_*=(9−2)/(9·2)=7/18. Seed t=0. Slopes x=42/25,y=48/25,z=3/5. Strict matching margins192/625,42/625; shared aux margin2907/6250; C0 margin1512/3125. Here d>D/2 (indeed δ1,R1 gives D=2d−m), so no all-axis obstruction claim; independent nondefectivity follows from same physical theorem.

## 5. Rigorous uniform threshold t≥1000 and exact verifier
The following short exact rational interval code independently checks all integer gates of earlier general theorem for the ENTIRE ray t≥1000, not sampling or huge Jacobians. It computes exact polynomial s,h quotients and root identities for the given family; checks seed integers, denominators step P. For linear dimension X=A t+B, bounds X/t by A+min(0,B/T), A+max(0,B/T); for quadratic h similarly bound h/t² with constant terms divided by T,T² (safe all t≥T). h_b/t∈[h_low/r_high−1/T,h_high/r_low+1/T] covers all floor/ceil balanced distributions. Choose x_b=floor(x_mid t),y_b=floor(y_mid t) where x_mid,y_mid exact rational midpoints of limiting feasible matching intervals; verify uniform upper/lower bounds including −2, own reserved −1, type counts. Scale pair floor counts by t lower/upper conservative; scale tile-product bounds by t² and matching losses O(1/T). Bound outside each type population by (h_lo−(h_b_hi+r_hi)/T)/2 scaled t². Greedy exclusive capacities and shared residual/simple conditions checked. Neutral s_b lower bound and C0 H0/retained/max exclusive bounds checked the same way. Type populations lower bound h_lo/2−r_hi/T. All strict certificate margins printed. Integer monotonicity and rational interval arithmetic, not floating point or sampled t claims.

Code SHA256 80b67ff7a6ee52f2121d5bc8f910018065b555bf1390056f182faa9d6d130843 (UTF8 LF final LF). Executed exit0.

```python

from fractions import Fraction as F
from math import lcm
import sympy as S

t=S.symbols('t')
families=[
('perfect-m4d2',4,2,0,74*t+46,75*t+47,132*t+83,160*t+101),
('upper-m5d1',5,1,-1,1191*t+39,646*t+21,1351*t+45,1374*t+53),
('lower-m5d2',5,2,1,1390*t+65,1484*t+69,2955*t+137,3525*t+167),
('upper-m5d2',5,2,-1,1126*t+37,1191*t+39,2461*t+82,2844*t+102),
('lower-m9d1',9,1,1,25*t+49,15*t+29,42*t+82,48*t+92)
]
def rat(x):
    return F(int(S.numer(x)),int(S.denom(x)))
def linear_iv(x,T):
    x=S.Poly(x,t);A=rat(x.coeff_monomial(t));B=rat(x.coeff_monomial(1))
    return (A+min(F(0),B/T),A+max(F(0),B/T))
def quadratic_iv(x,T):
    x=S.Poly(x,t);A=rat(x.coeff_monomial(t*t));B=rat(x.coeff_monomial(t));C=rat(x.coeff_monomial(1))
    return (A+min(F(0),B/T)+min(F(0),C/T**2),A+max(F(0),B/T)+max(F(0),C/T**2))
def verify(case,T):
    name,m,delta,R,p,r,a,b=case
    c=m*r+1;d=m*p+1;D=S.expand(a+b+c+d-3);N=S.expand(a*b*c*d)
    SS,rem=S.div(N-R,D,t);assert rem==0
    h=S.cancel((SS-(m-1)*p-1)/d)
    assert h.is_polynomial(t) and SS.subs(t,0).is_Integer and h.subs(t,0).is_Integer
    L=D-d;g0=S.expand(p*delta-r-R);g=S.expand(g0+r);q0=S.expand(a+b-2-g0)
    assert S.expand(a+b-2-m*g0-delta)==0
    assert S.expand(a*b*c-SS-h*L-(L-g))==0
    P0=lcm(*[int(S.denom(v)) for v in S.Poly(SS,t).all_coeffs()],*[int(S.denom(v)) for v in S.Poly(h,t).all_coeffs()])
    alo,ahi=linear_iv(a,T);blo,bhi=linear_iv(b,T);rlo,rhi=linear_iv(r,T)
    nAlo,nAhi=linear_iv(a-r,T);nBlo,nBhi=linear_iv(b-r,T)
    hlo,hhi=quadratic_iv(h,T)
    q0lo,q0hi=linear_iv(q0,T);g0lo,g0hi=linear_iv(g0,T)
    hblo=hlo/rhi-F(1,T);hbhi=hhi/rlo+F(1,T)
    # choose midpoint in exact slope matching interval, then floor(t*mid).
    A=rat(a.coeff(t));B=rat(b.coeff(t));Z=rat(r.coeff(t));HH=rat(S.Poly(h,t).coeff_monomial(t*t));hb=HH/Z
    na=A-Z;nb=B-Z
    xmid=(max(F(0),hb-nb)+min(hb/2,Z))/2
    ymid=(max(F(0),hb-na)+min(hb/2,Z))/2
    xlo,xhi=xmid-F(1,T),xmid;ylo,yhi=ymid-F(1,T),ymid
    # type counts u=ceil(hb/2)-1 and v=floor(hb/2). conservative lower
    ulo=hblo/2-F(1,T);vlo=hblo/2-F(1,T)
    checks={}
    checks["r_and_g"]=(rlo*T>=4 and g0lo*T>=2 and rlo>g0hi)
    checks["nonreserved"]=(min(nAlo,nBlo)*T>=m+1)
    checks["matching_x"]=(xlo>=max(F(0),hbhi-nBlo) and xhi<=min(ulo-F(2,T),rlo-F(1,T)))
    checks["matching_y"]=(ylo>=max(F(0),hbhi-nAlo) and yhi<=min(vlo,rlo-F(1,T)))
    # actual normalized w_b=(h_b-1)-x_b-y_b ≤ hbhi-xlo-ylo
    whi=hbhi-xlo-ylo
    PAlo=nAlo/2-F(2,T);PAhi=nAhi/2;PBlo=nBlo/2-F(1,T);PBhi=nBhi/2;PRlo=rlo/2-F(1,T)
    TA=max(F(0),PAlo*PRlo-xhi/T)
    TB=max(F(0),PRlo*(PBlo-F(1,T))-yhi/T)
    TS=max(F(0),PAlo*PBlo-whi/T)
    poplo=(hlo-(hbhi+rhi)/T)/2
    CA=min(poplo, max(F(0),2*TA-2*PAhi/T))
    CB=min(poplo, max(F(0),2*TB-2*PBhi/T))
    zhi=hhi-CA-CB
    checks["aux"]=(2*TS>=zhi)
    checks["simple"]=(4*(m-2)*TS-m*zhi>=m*hbhi/T)
    Sb_lo=m*alo*blo-m*hhi-(ahi+bhi)*hbhi-F(m-1,T*T)
    checks["neutral"]=(Sb_lo>=(m+1)*hbhi/T+m*bhi/T+(m-1)*rhi/T)
    H0lo=hlo;H0hi=hhi+q0hi/T
    L0hi=ahi+bhi
    forced_hi=(m*L0hi+2*rhi)/T
    allowed_lo=alo*blo-rhi*rhi-F(m,T*T)
    checks["C0cells"]=(H0lo>=forced_hi and H0hi<=allowed_lo)
    Xhi=max((2*m+2)*rhi/T,H0hi-nAlo*nBlo+F(m,T*T))
    typelo=hlo/2-rhi/T
    checks["C0fill"]=(typelo>=Xhi+(2*rhi+2*hbhi)/T)
    assert all(checks.values()), (name,T,checks)
    print(name,T,"all gates verified; t step",P0, "matching targets",xmid,ymid,
          "aux margin",str(2*TS-zhi),"C0 margin",str(typelo-Xhi-(2*rhi+2*hbhi)/T))
    return SS,h,P0
if __name__=="__main__":
    for family in families:
        verify(family,1000)
```

Exact stdout:
```
perfect-m4d2 1000 all gates verified; t step 37 matching targets 2135/74 3171/74 aux margin 417869350974701/693750000000 C0 margin 879514443474701/693750000000
upper-m5d1 1000 all gates verified; t step 397 matching targets 350105/1588 368367/1588 aux margin 6924831334778780377/32057750000000 C0 margin 8068939804715840127/32057750000000
lower-m5d2 1000 all gates verified; t step 139 matching targets 948479/1112 1265399/1112 aux margin 8246049355476785847/20627600000000 C0 margin 23690462871976216247/20627600000000
upper-m5d2 1000 all gates verified; t step 563 matching targets 409566/563 1034761/1126 aux margin 108092271527472531607/335266500000000 C0 margin 290097926623065726607/335266500000000
lower-m9d1 1000 all gates verified; t step 25 matching targets 279/25 354/25 aux margin 360007399997/1250000000 C0 margin 377466723747/1250000000
```

## 6. Boundaries / no overclaim
This is a universal parameter-recognition theorem FOR affine progressions satisfying exact congruences + the strict open capacity region, not an assertion existence of root triples or seeds for every m,δ,R. Some rational root equations may have no rational solution; others no seed in a desired slope region. Numerical search failure is not a mathematical exclusion. Outside the strict slope region the exact integer gates may still hold with sharper packing (as earlier finite residuals). The exact necessary template identity mR=dδ−L excludes the specific skew R−1 family from THIS singleton equal-width construction; multi-donor/variable-width theorem remains available but needs its actual local geometry. Opposite critical rank for room outside ±1/0 separate. New examples labelled all-axis blockage correctly; R=0 not inferred from ±1 proof, and m9δ1 R+1 not all-axis blocked. No H3 changes, no giant matrix replays, no Lean or global AOP completion claim.
