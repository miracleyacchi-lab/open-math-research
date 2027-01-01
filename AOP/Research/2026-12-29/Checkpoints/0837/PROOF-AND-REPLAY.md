# Multiple downgraded highs: negative mismatch with arbitrary critical rank-offset count

PAPER addendum to MultipleUpgradePath. The positive multiple-rank theorem is kept unchanged. Here a negative mismatch can require arbitrarily many removed high owners; downgraded vertices become genuine LOW words and may not send any high relation direction. We prove a sink-correct reversal of the centered path rounding, and real physical motions into the full enlarged sink demand using at most two extra moved axes. No Lean/H3 change.

## 1. Exact input and true changed central gaps

Use the same nonlinear systematic mixed-alphabet code, actual core (ambient N0, tangent D0), and baseline role bound Bcap. Keep the real independent ordinary core tangent premise at r0,r0+1,r0+2 (it is sufficient here even though r0+2 is not needed for downgrades). Write τ, P, M=P/τ, H=H_b+H_x, D=D0+H, g=N0−r0D, e=τg−D=−ε, R=P r0+M. Assume
    0<ε≤g−2, T=ceil(D/2)+ε,
    I=(τ−1−H_x)g−2H_b≥T,
    r0≥Bcap g+(2^(m+2)−1)(M−1)T.
Reserve THREE pairwise disjoint fallback pools of extra physical axes, each containing one mover axis and 2^ceil(log2(m+3)) spare axes for coloring m+2 possible moved positions. All alphabets≥2. They may overlap baseline role reservations, but are disjoint from one another and from the basis axes. Thus any move using at most two extra axes avoids one entire fallback pool. Physical slots, not physical axes themselves, will be distinct among separate roles.

The true critical equals
    r*=P N0/D=R−M ε/D.
Put j=floor(M ε/D) and ℓ=M ε−jD. The exact upper rank is R−j, lower is R−j−1 if ℓ>0 or the same R−j if ℓ=0. No assumption M ε<D. D=τg+ε and ε≤g−2 ensure 0<ε<D/2.

At each code vertex i set a downgrade choice x_i∈{0,1}. If x_i=0 it is still a high with r0+1 owners and actual relation kernel d=F+ε, where F=(τ−1)g−H. Its original low assignment remains unchanged, true total demand F, and its internal own-box demand at least I (all its singleton neighbors still have gap g−1, because code min3 ensures no other high neighbors). If x_i=1 it has r0 owners and is now a true LOW word with gap g. Its former assigned singleton lows now have gap g instead of g−1; nonsingle lows stay g. Enlarge its assigned target set by adding this downgraded word itself; the total new demand is
    F_root=F+H+g=τg=D−ε,
and it has ZERO high relation supply. All distinct groups of assigned targets remain disjoint, including downgraded words which were formerly no low's target. These are exact actual central gap formulas. Thus at any code vertex the supply-minus-demand is δ_i^−=ε−D x_i, while actual total rank count is R−Σ x_i.

## 2. Reversed centered path with genuine sinks (not artificial emitting highs)

Use the ACTUAL Hamiltonian path of systematic high boxes from MultipleUpgradePath. Nearest rounding of i ε/D uses k_i=floor(i ε/D+1/2), increments x_i=k_i−k_(i−1). Its positive-model prefix p_i^+=D k_i−i ε is in (−D/2,D/2]. At any unchanged nearest upgrade (x_i=1),
    p_(i−1)^+≤−D/2+ε<0 and p_i^+>D/2−ε>0.
Indeed (i−1)ε lies strictly before the next half-threshold and within ε of it, while i ε has just crossed it. This strict sign at unchanged upgrade vertices is essential: after reversing edge signs, those now downgraded vertices receive from adjacent edges and never emit.

We use the exact integer rounding constructions of MultipleUpgradePath with its positive imbalance model D x_i−ε. Denote signed edge prefixes chosen there by p_i^+, and reverse them p_i^−=−p_i^+. Net outgoing in the reversed path equals the actual δ_i^− with the suitable unused supply or low slack. We verify the sign changes and capacity details that are NEW for downgrades.

### Upper, j downgrades (fill all actual low demands)

Use MultipleUpgradePath's positive LOWER construction, which chooses exactly j upgrades and positive-model unused low slack L_i summing ℓ. Reverse the fluxes and convert L_i into unused HIGH supply U_i=L_i in the actual negative model. Every such slack host is a nondowngraded high: if ℓ<D/2, the sole slack is at M and x_M=0, because (M−1)ε≥jD+ℓ−ε>jD−D/2, so k_(M−1)=k_M=j. If ℓ≥D/2, positive lower removed its last upgrade at k and placed slack only at k and possibly k+1; both x values are zero, since this was the last upgrade. Thus U_i never belongs to an actual zero-supply downgraded vertex, and it fits d=F+ε≥I≥T since L_i≤T.

At every retained x_i=1 all prefixes at and before/after that upgrade are unchanged nearest prefixes (slack only at the end or after the removed LAST upgrade). The strict signs above imply actual reversed flows both into that vertex, never out. With its net δ_i^−=−(D−ε), it receives exactly its enlarged full demand D−ε. At every nondowngraded vertex the reversed incoming equals the positive path's outgoing total, max(−p_(i−1)^+,0)+max(p_i^+,0). If both signs contribute, that total equals positive net δ_i^+=−ε+L_i≤L_i≤T, since x_i=0. Otherwise at most one flux contributes and its magnitude≤T by the positive rounding lemma. Thus every actual active high's INTERNAL assigned low pool can accept the needed incoming replacements, ≤I. The net supply used at each high is d−U_i, all low demands filled. Actual rank count R−j is the true upper.

### Lower, ceil(M ε/D) downgrades (use ALL active high directions)

Use the positive UPPER rounding construction (with its unused high capacities U_i), but with the following small endpoint adjustment if an extra final upgrade is added. Actual negative lower uses target slack L_i=U_i; all active high supplies must be used.

If ℓ=0, nearest rounding exact, no slack. If ℓ≥D/2, nearest already has j+1 downgrades, put U_M=D−ℓ≤D/2 as positive upper, with prior prefixes unchanged and adjusted p_M^+=0. Any final downgraded vertex also has preceding prefix negative by the nearest threshold so it remains a true sink. Its target slack≤D/2<D−ε; any nondowngraded final vertex has U_M fitting its internal pool.

If 0<ℓ<D/2, positive upper adds one last upgrade at M (x_M previously0 by its proved rounding inequality). Its prior prefix p_(M−1)^+ equals ε−ℓ (using k_(M−1)=j), which could be positive. To keep the last DOWNGRADED vertex a sink, if p_(M−1)^+≤0 use positive upper unchanged with U_M=D−ℓ≤D−ε. Otherwise (p_(M−1)^+=ε−ℓ>0), put
    U_(M−1)=ε−ℓ, U_M=D−ε.
All earlier prefixes unchanged, the adjusted prefix at M−1 now zero (subtract precisely the surplus), p_M^+=0, same total unused positive supply D−ℓ. This case necessarily M≥2 because p_0=0. Actual last downgraded vertex has all its D−ε target demand designated slack and no incoming/outgoing; any other changed slack at M−1 is ≤ε. If M−1 itself is an existing nearest upgrade, its preceding prefix retains negative sign and its adjusted following prefix is 0, so it too is an actual sink. Its slack fits D−ε. All other retained downgrades have their original nearest threshold signs. Thus no downgraded vertex emits in ANY case. Its received amount is exactly D−ε−L_i, all nonnegative. Edge fluxes remain bounded by D/2 (the only prefix adjustment sets one to zero).

For a nondowngraded vertex without slack, reversed incoming consists of at most one edge: both in would imply positive-model net outgoing >0, but x_i=0 gives positive δ_i^+=−ε−U_i<0. So incoming≤T. If slack is placed at final nondowngraded M (nearest j+1 with ℓ≥D/2), its positive net −ε−U_M<0 and terminal prefix zero force prior p_(M−1)^+=ε+U_M>0; reversed incoming there is zero, and L_M≤D/2. If slack is placed at an active M−1 in the endpoint adjustment, after its following prefix is set to zero, incoming≤D/2 and L_(M−1)≤ε. Hence EVERY active vertex has incoming+L_i≤T≤I_i. Actual root vertices have incoming+L exactly D−ε, their total enlarged pool. All active high directions can now be used, with no low overfill. The unchanged counts and total slack show exact lower rank R−ceil(M ε/D). This proves the signed path allocation with actual zero-supply sinks, rather than treating down-count words as highs.

## 3. Actual cross-transfer motions into enlarged downgraded targets

For every path edge from an active high p to active high q (or to downgraded vertex q), the systematic code implies their extra tuples differ in exactly ONE extra coordinate. At an active receiver choose target replacements only in its OWN-box internal pool; any slack there is also inside that pool. The verified incoming+slack bound allows integral disjoint replacements of its own baseline supplies. At a downgraded receiver there is NO baseline supply; choose incoming units arbitrarily within its entire enlarged assigned target demands, exact total D−ε at upper or D−ε−L_i at lower, with no other arrivals. Slack at that receiver can be placed within the remaining demand. All assignments remain disjoint by their previously established ownership.

Any selected target v of downgraded receiver q is (i) q itself, (ii) a low of its own box, or (iii) one of its extra-coordinate singleton targets in another box. From p to v at most TWO extra coordinates differ (one from p→q and, in case iii, one from q→v), plus at most m basis coords. It is not p itself nor a singleton neighbor of p: q has distance≥3 from p; its singleton targets were uniquely assigned to q, and its nonsingle assigned lows had no high neighbor. In case active receiver, the earlier positive proof gives the same bound with one extra coord. Thus every new target move has 2..m+2 actual changed coordinates. Choose one entire fallback pool avoiding those at most two changed extra axes, which exists by the THREE disjoint pools. Its mover's actual off-axis arm and its proper subset donors on the unused colored spares permit the exact higher-order donor proof on these literal basis AND extra axes. The coloring indices for the at most two extra changed positions can be m+1,m+2, representing distinct actual axes. Every duplicate class still has pairwise distance≥3 and is distant to its target, including when target is the downgraded word itself. Every mover is adjacent only to designated still-active high among all actual highs (subset of min3 C). All correction sources are active by the verified sink property.

The baseline references use only active highs' original assigned flows; at most Bcap g slots per word, since omitted downgraded baseline units and removed units free slots. Each of ≤(M−1)T new integral edge units needs ≤2^(m+2)−1 actual owner slots; the explicit §1 margin ensures distinct allocation even in worst concentration. Every populated word has r_w≥r0, so this remains true at downgraded vertices. The established arbitrary independent-core local relation coefficient and distant probe rank-open theorem under separated equal-core classes applies at ALL words, including downgraded word's true low conormal. The literal moving-arm and proper-donor cancellation then proves expected actual upper spanning and lower independence at the stated ranks. Adding/deleting true marks supplies all ordinary secant ranks. Nothing assumes positive-model flux sources are actual highs; the genuinely reversed sink proof is what makes these motions possible.

## 4. Explicit negative low-aspect families with arbitrarily many removed rank units

Take a mixed-alphabet system from MultipleMoverArbitraryList with Bcap≤τ/2, n_min≥4m, m≥4, s≤2^m−1 and the three fallback pools above. Let K=H−2≥6. For any desired integer h≥2, put
    ε=3τK³, S=8τK²,
and impose
    M ε≥2h S²(h+3), ε≥5832h(2^(m+2)−1).
These explicit inequalities have solutions for arbitrary h: e.g. m=6, s=57, all appended dimensions n sufficiently large n≥24. There are 51 extra axes, exactly enough for three disjoint pools of 17 axes, and enough distinct supports since s≤63. Baseline role gate holds; M=n^51, τ=n^6, H=57(n−1), so M ε grows faster than S² and ε unbounded. n need not be prime or prime power.

Choose x∈S Z in interval [M ε/(2hS), M ε/(hS)] with M ε/(Sx) nonintegral. Interval length≥(h+3)S gives at least h+3 multiples; at most h+1 candidate integers h,...,2h can be the exact quotient, each excluding at most one x. Then x≥(h+3)S. Define negative low-aspect true core as in LowAspect:
    α=β=τK²−1, γ=6τK²+2, x=S t,
    (a,b,c)=(αx+K, βx+K, γx−3K),
    r0=αβγ S t²+(−3Kαβ+Kαγ+Kβγ)t.
Then D=Sx, e=−ε, τN0+ε=D(τr0+1), g=(D−ε)/τ by exact polynomial congruence. This gives the true critical
    r*=R−M ε/(Sx)
with h≤M ε/(Sx)≤2h and noninteger. Thus there are arbitrarily many true DOWNGRADE units, not the earlier R−1,R case.

The separate bounded-core proof's dimension bounds (all between D/9 and D, unique largest c, strict balanced, min≥161, ratio≤9) use only x≥K and D≥3000, satisfied here. CP0284 strict balanced lower-only theorem supplies actual independent core at the needed own counts: g/D≤1/τ, hence r0≥D²/1458, and r0H≥2D gives (r0+2)D0≤N0 just as the earlier proof. No upper/core AOP assumption or H3 claim. Our new g condition follows from D=Sx≥S²=64τ²K⁴>(τ+1)ε+2τ, since ε=3τK³ and K≥6. Thus 0<ε≤g−2 and g≥16. With H_x≤τ/4 by the same largest-basis estimate and H_b≤τ−1, I≥(5τ/8−1)g. Now T=ceil((τg+ε)/2)+ε≤(τ+3)g/2 since ε≤g−2. As τ≥16^m>20, I≥T. Finally Bcap g≤D, r0−Bcap g≥D²/2916; D/M≥ε/(2h)≥2916(2^(m+2)−1). Since T≤D, this provides the exact new complete role margin. Hence all premises of the negative path theorem hold simultaneously, proving both true adjacent ranks and ALL ranks in these explicit infinite families with arbitrarily many shrink units. Core low-aspect bound refers only to its true three factors, not all appended factors. Arbitrary preassigned full format or density remains unresolved.

## 5. Replay

New reverse-sink arithmetic grid checks both negative lower and upper, including the endpoint slack adjustment and no downgraded vertex emitting. It verifies actual root enlarged demand satisfaction and active target/slack bounds, not just positive flux reversal. Explicit negative large profiles check low-aspect strict core scope, slot margins, genuine nonintegral h..2h downward-offset ranks. No tensor or old rank computations.

```python
#!/usr/bin/env python3
"""Negative multiple-downgrade true-sink path and low-aspect profile replay."""
from math import prod
from fractions import Fraction
def reverse_flux(D,e,M,lower):
    j,l=divmod(M*e,D)
    k=[(2*i*e+D)//(2*D) for i in range(M+1)]
    x=[k[i+1]-k[i] for i in range(M)]
    slack=[0]*M
    if not lower: # negative upper = reversed positive lower
        if 2*l<D:slack[-1]=l
        else:
            last=max(i for i,v in enumerate(x) if v);x[last]=0
            if last==M-1:slack[last]=l
            else:slack[last]=D//2;slack[last+1]=l-D//2
        assert sum(x)==j
    else: # negative lower = reversed positive upper, endpoint correction
        if l:
            if 2*l<D:
                assert x[-1]==0;x[-1]=1
                prev=e-l
                if prev>0:
                    assert M>=2
                    slack[-2]=prev;slack[-1]=D-e
                else:slack[-1]=D-l
            else:slack[-1]=D-l
        assert sum(x)==j+int(l>0)
    p=[0]
    for u,a in zip(x,slack):p.append(p[-1]+e-D*u+(a if lower else -a))
    T=(D+1)//2+e
    assert p[-1]==0 and min(slack)>=0 and max(map(abs,p))<=T
    for i in range(M):
        inc=max(p[i],0)+max(-p[i+1],0)
        out=max(-p[i],0)+max(p[i+1],0)
        if x[i]:
            assert out==0
            if lower:assert inc+slack[i]==D-e
            else:assert inc==D-e and slack[i]==0
        else:
            if lower:assert inc+slack[i]<=T
            else:assert inc<=T and slack[i]<=T
    return p,x,slack
cases=0
for D in range(3,71):
    for e in range(1,(D-1)//2+1):
        for M in range(1,81):
            for lower in [False,True]:
                reverse_flux(D,e,M,lower);cases+=1
print(f"PASS: {cases} negative path cases; every downgraded vertex is a true sink, exact demand/slack bounds")
large=0
for m in [6,7,8]:
    s=m+3*(1+(1<<(m+2).bit_length()))
    assert s<=2**m-1
    for n in [4*m,10*(4*m),101*(4*m)]:
        ns=[n]*m;qs=[n]*s;tau=n**m;P=n**s;M=P//tau
        H=s*(n-1);Hb=m*(n-1);Hx=H-Hb;K=H-2
        Bcap=s+sum(prod(ns[i+1:]) for i in range(m))+prod(v+1 for v in ns)-tau-1
        assert 2*Bcap<=tau
        eps=3*tau*K**3;S=8*tau*K*K
        for h in [2,10,50,100]:
            if M*eps<2*h*S*S*(h+3) or eps<5832*h*(2**(m+2)-1):continue
            lo=(M*eps+2*h*S*S-1)//(2*h*S*S)
            hi=M*eps//(h*S*S)
            t=lo
            while M*eps%(S*S*t)==0:t+=1
            assert t<=hi
            x=S*t
            al=be=tau*K*K-1;ga=6*tau*K*K+2
            a,b,c=al*x+K,be*x+K,ga*x-3*K
            N0=a*b*c;D0=a+b+c-2;D=D0+H
            r0=al*be*ga*S*t*t+(-3*K*al*be+K*al*ga+K*be*ga)*t
            g=N0-r0*D
            U,V,W=sorted([a,b,c]);assert 161<=U<=V<W<(U-1)*(V-1) and W<=9*U
            assert D==S*x and tau*g-D==-eps and r0>0 and (r0+2)*D0<=N0
            T=(D+1)//2+eps;I=(tau-1-Hx)*g-2*Hb
            assert 0<eps<=g-2 and I>=T and r0>=Bcap*g+(2**(m+2)-1)*(M-1)*T
            R=P*r0+M;off=R-Fraction(P*N0,D)
            assert off==Fraction(M*eps,D) and h<=off<=2*h and off.denominator>1
            large+=1
print(f"PASS: {large} negative bounded-aspect profiles with multiple nonintegral downgrades; exact core, slot and capacity")
```

```
64ca7fcdf0d177f04a34c7eb8c131a3490238bdf263aa6baa3655db297c2d43c  -
PASS: 190400 negative path cases; every downgraded vertex is a true sink, exact demand/slack bounds
PASS: 36 negative bounded-aspect profiles with multiple nonintegral downgrades; exact core, slot and capacity
```
