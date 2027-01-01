# Constant-fraction nonperfect mixed-code density via Pell intercept families

PAPER addendum to MultipleUpgradePath and MultipleDowngradePath. Removes the extra condition |e|≤g−2 from those two actual physical path theorems and gives new fixed-appended-list families with signed |e|/D→1/10, not a vanishing density perturbation. The genuine low-aspect three-core grows along explicit norm-one Pell sequences. All mixed code/path/fallback actual donor and CP0284 lower-only inputs are used at their exact gates. No Lean/H3 change or unrestricted AOP conclusion.

## 1. Exact weakened path gates and why every previous flux proof still applies

Retain the systematic mixed-code hypotheses, actual core independence at r0,r0+1,r0+2, and baseline role bound Bcap. Write N0,D0 for the core, D=D0+H, g=N0−r0D, e=τg−D, ε=|e|, Tflux=ceil(D/2)+ε, R=P r0+M. Replace the old extra hypothesis 0<ε≤g−2 by
    g≥2, 0<ε<D/2,
and for positive e additionally H≤D/2. Keep all other internal capacity, role-slot and fallback-pool hypotheses:
    I=(τ−1−H_x)g−2H_b≥Tflux,
    r0≥Bcap g+(2^(m+1)−1)(M−1)Tflux  if e>0,
    r0≥Bcap g+(2^(m+2)−1)(M−1)Tflux  if e<0,
plus respectively two or three disjoint fallback actual physical pools as specified in the previous proof. This is the general enlarged exact sufficient gate.

We enumerate EVERY place the removed inequality could have been used. In the positive proof, singleton low gaps after upgrading are g−2, nonnegative already under g≥2; unchanged singleton gaps g−1, all other gaps g, so the actual demand formulas remain exact. High relation dimensions are d_i=F−e+D0 x_i. Since F≥I, F−e≥I−e≥ceil(D/2)>0. Thus the actual vertices still are highs and all generic core coefficient probes are valid. Centered nearest rounding uses only 0<e<D/2: increments are 0 or1, half-threshold prefix bounds, penultimate index argument, and both slack case inequalities in MultipleUpgradePath §2 all already stated and proved in just those terms. In the positive upper final added-root case the unused high directions may have amount D−ℓ<D. It fits because upgraded d_i=F−e+D−H≥D, using the explicit NEW H≤D/2 and F−e≥ceil(D/2). The original proof had derived H<D/2 from the old stronger e≤g−2; this is the only capacity fact now assumed separately. The other final unused amount≤D/2 obviously fits ordinary d_i≥ceil(D/2). All internal pool replacements use incoming+slack≤Tflux from the same rounding proof. Real movers/spares, core duplicate class rank opens, and slot count depend on the stated physical geometry and Tflux, not on the ratio e/g. Thus all previous steps and true ranks R+floor(Me/D), R+ceil(Me/D) remain valid including integral equality.

In the negative proof the actual nondowngraded high d=F+ε>0 and singleton gaps g−1≥0, downgraded root true demand D−ε and zero supply formulas remain exact, with g≥2. All reversed prefix inequalities/sink signs, endpoint slack shift ε−ℓ≤ε and capacity D−ε>ε use precisely ε<D/2 (as was already used in MultipleDowngradePath §2). At active vertices the unused high amounts fit d≥I≥Tflux, and incoming+target slack fits I by the previous proof. At downgraded root vertices incoming+slack is exactly D−ε with no outgoing. Real target moves to their enlarged assigned set still use at most two changed extra axes, and the exact three-pool actual donor and slot hypotheses are retained. No old inequality depends on ε≤g−2 other than giving ε<D/2 and positive gaps, which are now supplied directly. Thus all negative rank conclusions R−ceil(Mε/D), R−floor(Mε/D) hold under this enlarged gate. In both cases Tflux≤D because ε<D/2 is an integer inequality. All ordinary ranks follow from the same actual lower-independent/upper-spanning via deletion/addition. This proof is an assumption audit of the actual path theorems, not a substitute finite arithmetic test.

## 2. Fixed physical appended list and two Pell seed cores

Fix ONCE an actual appended dimension list satisfying the sufficient role gate of MultipleMoverArbitraryList (so the largest m basis sizes n_min≥4m, m≥4, and Bcap≤τ/2), and with three fallback pools as above. This permits entirely heterogeneous and nondivisor alphabets; no repeated largest size required. For the negative signature only also require τ even. Such fixed systems exist, e.g. m=6, s=57, all q_j a common EVEN integer n≥24. Then s≤63, supports and all role gates hold, and 51 extra axes supply 3 disjoint 17-axis fallback pools; baseline axes may coincide with fallback axes but actual slots do not.

Set K=H−2≥6, Θ=τK² fixed. We will construct true three-core dimensions via positive integer slopes α=β, γ with sum S=2α+γ and integer intercepts A,B,C satisfying
    A+B+C=−K,
    α B C + α A C + γ A B = S/τ,
    e=τ A B C.
These are precisely the exact density identities needed for the previous polynomial congruence, but the intercepts now vary unboundedly while the slopes remain FIXED.

Negative seed:
    α=Θ−1, γ=6Θ+2, S=8Θ,
    (A_0,B_0,C_0)=(K,K,−3K).
Its constant coefficient is 8K²=S/τ, its product negative.

Positive seed:
    α=4Θ−1, γ=20Θ+2, S=28Θ,
    (A_0,B_0,C_0)=(−4K,−K,4K).
Its constant coefficient is 4K²(γ−5α)=28K²=S/τ, its product positive.

All slopes positive, and in both cases p=γ−4α>0. Negative has p=2Θ+6 and positive p=4Θ+6. Put U=A+B, V=A−B, C=−K−U, X=pU−2αK. Direct substitution gives
    αBC+αAC+γAB = (p U²−4α K U−γ V²)/4.
Thus the exact desired constant coefficient equation is equivalent to the norm equation
    X²−Δ V² = W,
    Δ=pγ, W=4α² K²+4p S/τ.
Given an integral solution of this norm equation with X ≡ X_0 (mod 2p), V ≡ V_0 (mod 2p) for the seed, one recovers integral U=(X+2αK)/p with U≡U_0 (mod 2), then integral A=(U+V)/2, B=(U−V)/2 and C=−K−U. Both exact identities are preserved, since the displayed completion of square is reversible and W is fixed.

The Pell discriminant Δ is a positive NONSQUARE integer. Negative: Δ/4=(Θ+3)(3Θ+1)=3Θ²+10Θ+3≡3 mod4 since τ even, Θ even. Positive: Δ/4=(2Θ+3)(10Θ+1)=20Θ²+32Θ+3≡3 mod4 for every integer Θ. A square Δ divisible by4 would have integer-square Δ/4, contradiction.

By the standard Pell theorem (for every positive nonsquare integer Δ there exist positive integers u>1,v>0 satisfying u²−Δ v²=1, constructible from the periodic continued fraction of √Δ), take a nontrivial positive norm-one unit u+v√Δ. Its multiplication matrix [[u,Δv],[v,u]] has determinant1, hence is invertible modulo 2p in the finite matrix group. Some positive power is the identity modulo 2p. Replace our unit by this positive power μ>1. Its coefficients are congruent to (1,0) mod2p. Then
    X_l+V_l√Δ=(X_0+V_0√Δ) μ^l,  l=1,2,...
is an explicit infinite integral Pell sequence, with identical W, X_l≡X_0 mod2p, V_l≡V_0 mod2p. All congruence and parity requirements hold at every iterate; A_l,B_l,C_l are therefore genuine integer intercepts, not formal algebraic dimension values. No number-theoretic conjecture is assumed.

The sizes and signs eventually have the intended behavior. The real conjugate of μ is μ^−1. Since X_0+V_0√Δ≠0 (norm W>0), the standard exact conjugate formulas imply |X_l|→∞ with sign of that seed expression, and V_l/X_l→1/√Δ. In the negative seed U_0=2K,V_0=0 gives X_0=2K(p−α)>0; in positive seed U_0=−5K,V_0=−3K gives X_0<0 and V_0<0. Thus eventually U_l=(X_l+2αK)/p has positive sign for negative seed, negative sign for positive seed, and V_l/U_l→p/√Δ=√(p/γ)∈(0,1). Consequently A_l,B_l share the sign of U_l, each grows positively proportioned to |U_l|, and C_l=−K−U_l has the opposite sign. The integer product e_l=τ A_l B_l C_l has indeed the named sign. Moreover ε_l=|e_l|→∞ and ε_l/max(|A_l|,|B_l|,|C_l|)→∞ because all three magnitudes grow proportionally to |U_l| and their product cubically. These are elementary exact-sequence asymptotics, used only to guarantee the following explicit finite inequalities eventually hold.

## 3. Exact nonintegral critical with asymptotically CONSTANT mismatch fraction

For a sufficiently advanced Pell iterate drop subscript l, define A,B,C,e,ε as above and Lmax=max(|A|,|B|,|C|). Impose the following effective inequalities on the iterate, all eventually true:
    ε≥(M+3) S²,
    10ε≥max(4000,3τ,40H,90 Lmax,4000(2^(m+2)−1) M).
The first follows from unbounded ε with all τ,H,M,S fixed. The second follows from unbounded ε and ε/Lmax→∞; all other entries are fixed constants. Thus one can simply advance Pell iterations until these explicit integer gates hold.

Choose the unique next STRICT multiple of S² above 10ε, explicitly
    D=S²(floor(10ε/S²)+1),
so 10ε<D≤10ε+S²≤11ε. It produces a genuine nonintegral rank offset without any divisor search: 
    0 < M/10−Mε/D = M(D−10ε)/(10D) ≤ M S²/(100ε) <1/100.
If M/10 is integral, the quotient is just below that integer and within 1/100, hence nonintegral. Otherwise M/10 has fractional part at least 1/10, so subtracting less than 1/100 leaves it strictly in the same open unit interval. In either case floor(Mε/D)=ceil(M/10)−1 and ceil(Mε/D)=ceil(M/10) exactly. This is an effective single integer formula for D even when M enormous. Put x=D/S=S t with positive integer t. Now define the true physical three-core dimensions
    a=α x+A, b=α x+B, c=γ x+C, N0=abc, D0=a+b+c−2.
Because A+B+C=−K and K=H−2, D0+H=Sx=D exactly.

Expand N0=Q3 x³+Q2 x²+(S/τ)x+ABC, where Q3=α²γ, Q2=α² C+αγ(A+B). Define integer r0=Q3 S t²+Q2 t. Then the exact identity
    (τ N0−e)/D=1+τ r0
follows using x=S t and e=τABC, so
    g=N0−r0D=(D+e)/τ.
In particular g is an integer (equivalently also τg−D=e). The full critical is exactly
    r*=P N0/D=R+M e/D, R=P r0+M,
with M e/D noninteger by the D selection and the exact floor/ceil above. The added or removed rank-offset fraction has magnitude in [M/11,M/10], not a tiny rounding artifact. As Pell iterate→∞, ε→∞ while S,M fixed, and our D/ε lies in (10,10+S²/ε]; hence e/D actually tends to +1/10 or −1/10 with its named sign. This yields an infinite sequence of genuinely nonintegral criticals at constant nonzero density offset on the SAME fixed appended list. If M is chosen arbitrary large then the number of upgraded/downgraded high owners grows proportionally to M; for fixed M it approaches the fixed fraction M/10. No requirement that M e/D itself be small.

## 4. Verify ALL exact geometry, low-core scope, owner and slot gates simultaneously

For both slope choices, Θ huge under basis conditions, hence α/S≥1/9, γ/S≥1/9 and (γ−α)/S≥1/2 (direct from the displayed formulas; Θ≥9 suffices). Since D≥90 Lmax, every core dimension is at least D/9−D/90=D/10>0. Their sum D−K<D implies each is <D. The actual largest c is strictly larger than a,b: c−a=(γ−α)x+C−A≥D/2−2Lmax>0, similarly b. Thus sorted core aspect≤10, min≥D/10≥400≥161. The smaller (dimension−1) product exceeds D because (D/10−1)^2≥(D/11)^2>D for D≥4000. So this true core lies STRICTLY in the exact CP0284 lower-only scope (minimum≥161, unique largest, largest<(other−1)product). The earlier immutable CP0284 lower theorem (commit 7239926c0fc68b49a6cee424e31526f08dbd4a53, classification SHA b3e0e5aa492afc816263b8a00c7947d37a10c10f2136f25d69f39e95ac9a716d) gives genuine independent ordinary full core tangents at floor(N0/D0) and all smaller counts by deletion.

By D≥10ε, we have (9/10)D≤τg=D+e≤(11/10)D and D≥3τ, so g≥2 and g/D≤2/τ≤1. Since N0≥(D/10)^3,
    r0=(N0−g)/D≥D²/1000−1≥D²/2000>0.
Also r0H≥2D because D≥4000 and H≥1. Hence N0−(r0+2)D0=g+r0H−2D0≥0. The exact required own counts through r0+2 fit floor(N0/D0), so the above genuine strict balanced LOWER theorem indeed supplies all actual core independence needed. No unknown later theorem at this full format is assumed.

The weakened path hypotheses 0<ε<D/2 and H≤D/2 follow immediately from D≥10ε and D≥40H. Note the old condition ε≤g−2 generally FAILS here for large τ; this is a genuine enlargement.
The actual internal target capacity satisfies
    H_x+1≤τ/8
because chosen basis dimensions are the largest, H_x≤s n_max, so H_x/τ≤2^m/(4m)^(m−1)≤1/256 (using m≥4), and 1/τ≤1/65536. H_b≤H. Consequently, using D≥40H,
    I=(τ−1−H_x)g−2H_b
      ≥(7/8)τg−2H
      ≥(7/8)(9D/10)−D/20=59D/80.
On the other hand Tflux=ceil(D/2)+ε≤3D/5+1/2≤59D/80 since D≥4000. Thus the exact internal capacity gate holds for both signs.

Finally Bcap≤τ/2 and τg≤11D/10 imply Bcap g≤D. Therefore
    r0−Bcap g ≥ D²/2000−D ≥ D²/4000
             ≥ (2^(m+2)−1) M D
             ≥ (2^(m+2)−1)(M−1)Tflux.
The penultimate bound uses explicit D≥4000(2^(m+2)−1)M above; last uses Tflux≤D. This provides the exact global actual distinct owner-slot margin even for negative enlarged sink target transfers; positive needs only the smaller exponent m+1. The three reserved disjoint fallback pools supply the genuine higher-order donor role geometry for both signs. All required own counts, real local target capacities, path fluxes, actual motions, and slot bounds are fulfilled CONCURRENTLY. The actual two adjacent ordinary ranks R+ceil(M/10)−1, R+ceil(M/10) (positive) or R−ceil(M/10), R−ceil(M/10)+1 (negative) now follow from §1's enlarged gate, and all ordinary ranks by the actual independent lower and spanning upper. This proves the claimed fixed-appended-list constant-density family. It does NOT resolve arbitrary full formats or arbitrary density outside the exact capacity/role/core gates.

## 5. Reproducibility scope

A compact replay computes actual Pell units by continued fractions for small ALGEBRA-ONLY (τ,K) instances, raises each to the modular period, and checks the exact congruence, norm identity, intercept signs, polynomial division and nonintegral constant-fraction rank arithmetic; small toy tuples are not claimed to be actual code/core-rank examples. It also checks fixed valid LARGE appended profiles' exact seed and nonsquare identities without running huge Pell units, which can be arbitrarily expensive. The provided from-unit algorithm constructs the eventual integer intercept sequence for ANY valid actual fixed profile; termination of the explicit gates is proved above, not guessed from sample searches. The actual geometry and all eventual large-family inequalities have been proved symbolically; no earlier tangent rank or Lean proof is recalculated.

```python
#!/usr/bin/env python3
"""Pell intercept construction; exact arithmetic only, no tensor verification."""
from math import isqrt,prod
from fractions import Fraction
def seed(tau,K,sign):
    th=tau*K*K
    if sign<0:
        assert tau%2==0
        al,ga,S=th-1,6*th+2,8*th
        A,B,C=K,K,-3*K
    else:
        al,ga,S=4*th-1,20*th+2,28*th
        A,B,C=-4*K,-K,4*K
    p=ga-4*al;delta=p*ga
    U=A+B;V=A-B;X=p*U-2*al*K
    W=4*al*al*K*K+4*p*S//tau
    assert S==2*al+ga and A+B+C==-K
    assert al*B*C+al*A*C+ga*A*B==S//tau and S%tau==0
    assert X*X-delta*V*V==W
    assert delta%4==0 and (delta//4)%4==3 and isqrt(delta)**2!=delta
    return al,ga,S,p,delta,X,V,W
def mul(a,b,c,d,delta):
    return a*c+delta*b*d,a*d+b*c
def powpair(u,v,q,delta):
    a,b=1,0
    while q:
        if q&1:a,b=mul(a,b,u,v,delta)
        u,v=mul(u,v,u,v,delta);q//=2
    return a,b
def pell(delta):
    # Classical continued-fraction solution of norm +1 for nonsquare delta.
    a0=isqrt(delta);m=0;den=1;a=a0;p0,p1=1,a;q0,q1=0,1
    while p1*p1-delta*q1*q1!=1:
        m=den*a-m;den=(delta-m*m)//den;a=(a0+m)//den
        p0,p1=p1,a*p1+p0;q0,q1=q1,a*q1+q0
    return p1,q1
def congruent_unit(delta,p):
    u,v=pell(delta);mod=2*p;a,b=u%mod,v%mod;r,s=a,b;k=1
    while (r,s)!=(1,0):
        r,s=(r*a+delta*s*b)%mod,(r*b+s*a)%mod;k+=1
    u,v=powpair(u,v,k,delta)
    assert u>1 and v>0 and u*u-delta*v*v==1
    assert u%mod==1 and v%mod==0
    return u,v
def from_unit(tau,K,M,m,sign,u,v):
    # This generator can be used for an actual valid fixed profile given its
    # unit; the final conditions of the mathematical theorem are checked below.
    al,ga,S,p,delta,X0,V0,W=seed(tau,K,sign)
    assert u*u-delta*v*v==1 and u% (2*p)==1 and v%(2*p)==0
    X,V=X0,V0
    while True:
        X,V=mul(X,V,u,v,delta)
        assert (X-X0)%(2*p)==0 and (V-V0)%(2*p)==0 and X*X-delta*V*V==W
        U=(X+2*al*K)//p
        assert p*U==X+2*al*K and (U-V)%2==0
        A=(U+V)//2;B=(U-V)//2;C=-K-U
        assert A+B+C==-K and al*B*C+al*A*C+ga*A*B==S//tau
        e=tau*A*B*C;eps=abs(e);Lmax=max(abs(A),abs(B),abs(C))
        if sign*e<=0 or eps<(M+3)*S*S:continue
        if 10*eps<max(4000,3*tau,40*(K+2),90*Lmax,4000*(2**(m+2)-1)*M):continue
        D=S*S*(10*eps//(S*S)+1)
        assert 10*eps<D<=11*eps
        off=Fraction(M*eps,D);j=(M+9)//10
        assert j-1<off<j
        x=D//S;t=x//S;assert x==S*t
        a,b,c=al*x+A,al*x+B,ga*x+C
        N0=a*b*c;D0=a+b+c-2
        r0=al*al*ga*S*t*t+(al*al*C+al*ga*(A+B))*t
        g=N0-r0*D
        assert D==D0+K+2 and tau*g-D==e and tau*N0-e==D*(tau*r0+1)
        assert 0<eps*2<D and g>=2 and r0>0 and (r0+2)*D0<=N0
        return (a,b,c,r0,D,g,e)
def validate_actual(qs,m,result,Bcap):
    # Optional exact actual-profile arithmetic validation after obtaining a
    # congruent Pell unit. The caller must supply established code/role/pool hypotheses.
    a,b,c,r0,D,g,e=result;eps=abs(e)
    tau=prod(qs[:m]);P=prod(qs);M=P//tau
    H=sum(q-1 for q in qs);Hb=sum(q-1 for q in qs[:m]);Hx=H-Hb
    U,V,W=sorted([a,b,c]);D0=a+b+c-2;N0=a*b*c
    T=(D+1)//2+eps;I=(tau-1-Hx)*g-2*Hb
    assert 161<=U<=V<W<(U-1)*(V-1) and W<=10*U
    assert r0>0 and D==D0+H and N0-r0*D==g and (r0+2)*D0<=N0
    assert tau*g-D==e and g>=2 and 0<2*eps<D and H*2<=D
    assert I>=T and r0>=Bcap*g+(2**(m+2)-1)*(M-1)*T
    R=P*r0+M;j=(M+9)//10;star=Fraction(P*N0,D)
    assert (R+j-1<star<R+j) if e>0 else (R-j<star<R-j+1)
toy=0
for tau,K in [(2,6),(4,2),(3,3),(5,4)]:
    for sign in [-1,1]:
        if sign<0 and tau%2:continue
        al,ga,S,p,delta,X,V,W=seed(tau,K,sign)
        u,v=congruent_unit(delta,p)
        from_unit(tau,K,37,4,sign,u,v)
        toy+=1
print(f"PASS: {toy} algebra-only Pell units, congruence, exact polynomial and nonintegral fraction cases")
large=0
for m,n in [(6,24),(6,48),(6,100),(7,28),(7,56)]:
    s=m+3*(1+(1<<(m+2).bit_length()))
    assert s<=2**m-1
    tau=n**m;M=n**(s-m);H=s*(n-1);K=H-2
    Hx=(s-m)*(n-1);Hb=m*(n-1)
    Bcap=s+sum(n**(m-i-1) for i in range(m))+(n+1)**m-tau-1
    assert 2*Bcap<=tau and 8*(Hx+1)<=tau
    for sign in [-1,1]:
        al,ga,S,p,delta,X,V,W=seed(tau,K,sign)
        assert 9*al>=S and 9*ga>=S and 2*(ga-al)>=S
        assert H==Hb+Hx and M>0
        # Huge valid-profile Pell unit not searched here; symbolic proof
        # gives existence, and congruent_unit/from_unit implement it.
        large+=1
print(f"PASS: {large} actual mixed-code list seed/nonsquare/role checks; huge Pell searches deliberately not executed")
```

```
691db7a3a34b1cc1cb018d7e579311d5213b083c014d7a1a2f0003c709fd8b09  -
PASS: 6 algebra-only Pell units, congruence, exact polynomial and nonintegral fraction cases
PASS: 10 actual mixed-code list seed/nonsquare/role checks; huge Pell searches deliberately not executed
```
