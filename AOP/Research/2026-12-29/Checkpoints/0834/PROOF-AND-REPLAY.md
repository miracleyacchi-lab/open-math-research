# Multiple upgraded highs: nonperfect criticals with arbitrarily many rank-offset units

PAPER extension of NonlinearSystematicCode and MultipleMoverArbitraryList. Removes the earlier restriction M e<D for positive mismatch. The true number of extra ordinary rank units can now be arbitrarily large. The proof uses a genuine Hamiltonian path on actual systematic high boxes, centered integer rounding with bounded signed edge fluxes, and actual higher-order cross-extra physical donor motions (instead of only singleton crossing). It does not claim arbitrary density or full AOP. No Lean/H3 change.

## 1. Inputs, true critical counts and actual local demand

Take a full systematic mixed-alphabet code system from NonlinearSystematicCode (with its multiple-mover variant permitted). There are m basis axes, s total appended axes, τ=∏ basis sizes and M=P/τ systematic code highs, one in each box of extra labels. We consume the established exact symmetric assignment: each high owns τ−1 low targets, H of which are its Hamming-singleton neighbors, where H=Σ(q_j−1)=H_b+H_x, H_b=Σ_(basis)(n_i−1), H_x=Σ_(extra)(q_j−1). In its OWN systematic box it owns τ−1−H_x low targets, exactly H_b of them own-basis singleton neighbors. All other targets assigned to that high are extra-coordinate singleton neighbors in different boxes. The baseline owner role bound Bcap is as in the earlier actual donor theorem.

Let Y be any actual Segre core, ambient N0, affine tangent dimension D0, with genuine independent ordinary full core tangents at counts r0,r0+1,r0+2, r0≥1. Put
    D=D0+H, g=N0−r0D, e=τg−D, R=P r0+M.
Assume positive integer mismatch
    0<e≤g−2.
Set T=ceil(D/2)+e. Assume the following explicit capacity gates:
    I=(τ−1−H_x)g−2H_b ≥ T,
    r0≥Bcap g+(2^(m+1)−1)(M−1)T.
In addition to baseline mover/spare hypotheses, suppose there are TWO disjoint fallback pools of extra physical axes, each containing one nonzero mover axis and 2^ceil(log2(m+2)) distinct nonzero spare axes for coloring m+1 possible moved-coordinate positions. They may use axes reserved for baseline roles (owner SLOTS will be distinct), but the two fallback pools must be disjoint from EACH OTHER and wholly beyond the first m physical basis axes. Thus at most one fallback pool meets any single changed extra coordinate. All alphabets have ≥2 labels and can supply fixed nonzero offsets.

Then all ordinary secant dimensions of the full physical product are expected. More precisely write j=floor(M e/D), ℓ=M e−jD (0≤ℓ<D); the exact critical is
    r*=P N0/D=R+M e/D = R+j+ℓ/D.
The true adjacent ranks are R+j and R+j+1 if ℓ>0, or both R+j if ℓ=0. There is NO assumption M e<D. Because D=τg−e and 0<e≤g−2, H≤τ−1 and τ≥3, we have g≥3, e<D/2, D≥(τ−1)g+2 and H<D/2.

For a choice x_w∈{0,1} at each code high w, put r0+1+x_w owners there and r0 at every other word. The total actual rank count is R+Σ x_w. High privacy holds for the SAME set of code highs min3, even when many highs are upgraded. The actual generic-core central gap lemma gives every high an exact relation-kernel dimension
    d_w=F−e+D0 x_w, F=(τ−1)g−H,
every singleton low adjacent to w gap g−1−x_w (nonnegative), and every nonsingle low gap g. The true full low demand owned by this high is
    F_w=F−H x_w,
so its imbalance is δ_w=d_w−F_w=D x_w−e. Its OWN-box internal capacity is
    I_w=(τ−1−H_x)g−H_b(1+x_w)≥I≥T.
All these are actual dimension formulas independent of any desired final rank, not hypothetical residual counts. The baseline assignment of F_w units would need at most Bcap g role slots at any physical word (each unit multiplicity at most g). We will use a genuine integer path flow to replace some baseline units.

## 2. A bounded-flux centered integer rounding lemma

The graph of extra tuples is a product of complete graphs on their actual label sets. It has a Hamiltonian path: for one factor list all labels; recursively concatenate each next-label layer traversing the previous path alternately forward and backward. Within a layer only one earlier coordinate changes, and at layer boundaries the previous-factor tuple stays at the shared endpoint while one new coordinate changes. Transport this path to the systematic highs. Number the highs 1,...,M, each consecutive pair differing in precisely one EXTRA label (their actual basis high coords may also change).

Define k_i=floor(i e/D+1/2) for i=0,...,M; k_0=0. Since 0<e<D/2 each k_i−k_(i−1) is 0 or1. Nearest rounding uses those increments as x_i. Its raw prefix imbalance p_i=D k_i−i e lies in (−D/2,D/2]. Write j,ℓ as in §1.

We construct two choices (actual upgrade count, any local slack, directed edge fluxes). A signed edge flux p_i on edge i→i+1 means p_i>0 transfers p_i units to the right, p_i<0 transfers |p_i| units to the left. We always arrange p_0=p_M=0; then net outgoing at i is p_i−p_(i−1). Incoming total at i is max(p_(i−1),0)+max(−p_i,0). In particular if both terms are positive their sum is the negative net outgoing at i. All amounts below are integers.

### Lower (j upgrades; all actual high directions used)

Choose x_i summing exactly j and allow some unfilled low target demand L_i≥0, with no unused high directions. We want p_i=Σ_(h≤i)(D x_h−e+L_h).

* If ℓ<D/2 (including ℓ=0), nearest rounding already has k_M=j. Put L_M=ℓ and all other L_i=0. Then p_M=0 and earlier fluxes unchanged. The unused amount at M is ≤D/2; if incoming from previous is positive, the identity D x_M−e+L_M=−p_(M−1)<0 forces x_M=0 and incoming+L_M=e≤T.
* If ℓ≥D/2, nearest rounding has k_M=j+1. Let k be its last upgrade position, the first index with k_k=j+1. Remove this last upgrade (set x_k=0). Before k the old fluxes hold, and raw prefix q_i=jD−i e for i≥k. In particular −D/2−e<q_k≤−D/2 and p_(k−1)≤−D/2+e<0 (from the half-threshold defining k). If k=M, assign L_k=ℓ=−q_k<T, p_M=0, no incoming at k because p_(k−1)<0. If k<M, assign L_k=floor(D/2) and L_(k+1)=ℓ−L_k, all others zero. Then p_k=q_k+floor(D/2)≤0 and p_k>−e−1; for i≥k+1 the adjusted prefix is (M−i)e≥0 and <D/2. Thus p_M=0. At k the previous prefix is negative, so incoming+L_k=max(−p_k,0)+L_k=−q_k≤T. At k+1 the left prefix is nonpositive and right prefix nonnegative, hence no incoming, and L_(k+1)≤ceil(D/2)≤T.

In every case Σ x_i=j, Σ L_i=ℓ giving total balance, |p_i|≤T. At every vertex not hosting slack, if both incoming signs are present then their total is −(D x_i−e)=e (as x_i must be 0); otherwise incoming≤T. Thus at every vertex INCLUDING slack hosts,
    incoming_i+L_i ≤T≤I_i.
This is the crucial per-internal-box capacity inequality, not just bounded edge flux.

### Upper (ceil(M e/D) upgrades; all actual low demands filled)

If ℓ=0 use nearest rounding, all unused high supplies U_i=0 and p_i the original nearest prefixes. If ℓ≥D/2, nearest already has j+1 upgrades, excess global supply D−ℓ≤D/2. Set U_M=D−ℓ (only unused high directions at final high). This is ≤d_M since d_M≥F−e≥I−e≥ceil(D/2). All earlier edge fluxes stay as nearest prefixes; p_M=0. If 0<ℓ<D/2, nearest has j upgrades and x_M=0: indeed (M−1)e ≥ jD+ℓ−e > jD−D/2, so k_(M−1)=k_M=j. Add the extra upgrade at M and use unused supply U_M=D−ℓ<D; all other U_i=0. Since d_M (now upgraded) =F−e+D0≥D (F−e≥D/2 and H<D/2), the unused amount fits. Again p_i=Σ_(h≤i)(D x_h−e−U_h), earlier prefixes unchanged, p_M=0. In all upper cases Σ x_i=ceil(M e/D), edge |p_i|≤D/2≤T, incoming_i≤T: at nonfinal vertices both incoming signs imply net δ_i<0 giving total e; at final only one edge exists. Thus every internal low pool is large enough; upper leaves NO low slack. The lemma proves both exact rank-offset counts even for M e/D≫1.

## 3. Real cross-extra owner transfer and replacement of baseline units

Every directed flux p→q is between consecutive actual systematic highs. They differ in their extra tuple in exactly one coordinate j. We replace the corresponding amount of q's baseline supply to targets assigned to q INSIDE q's OWN box by actual new flow units from source p. For the lower, also remove L_q baseline units from that same internal pool (unfilled demand). All choices can be made disjoint with correct multiplicities since incoming+L_q≤I_q, and actual target demands are integral. For upper set L=0; unused source capacities are given by U. The final number of sends of high i is F_i−incoming_i−L_i+outgoing_i. By the signed flux identities it equals d_i for lower, or d_i−U_i for upper. Every low target receives within its exact capacity at lower, and its full exact capacity at upper. This proves the intended allocation using the actual neighboring-box geometry, not an abstract graph allowing impossible motions.

A selected target v in q's own box differs from p in exactly one extra coordinate j and at most m basis coordinates; at least one basis coordinate differs: otherwise v would be a singleton neighbor of p and assigned uniquely to p, contrary to being assigned to q. Its moved set J thus has size 2..m+1. Choose a fallback pool disjoint from j (one exists because the pools are disjoint); it is then wholly off J. Its mover lies on that pool's mover axis with a fixed nonzero offset, and its donors on the subset-color spares as before, now coloring subsets of [m] plus the changed j indexed m+1. Every nonempty proper subset uses the actual corresponding basis/extra intermediate word plus its fixed spare offset. Pairwise duplicate-class distances are ≥3 by the same color argument: distinct colors give two different spare axes plus at least one differing moved position, same color implies ≥3 differing moved positions; mover is additionally off every color spare. Mover and all donors are distant from the assigned target. Mover lies adjacent to designated source high p and cannot be adjacent to any other high by min3. All true motions are on the actual chosen physical axes, and the selected incoming off-axis arm expands with literal t^|S| pure-core terms, proper terms canceled by the immobile same-core donor columns. Thus the exact previously established physical HigherWordDonorTransfer and GenericCoreDonorLower mechanisms apply to these additional moved EXTRA directions, just as to the baseline basis directions.

The number of new tree/path units is ≤(M−1)T, each consuming at most 2^(m+1)−1 actual slots. The baseline uses at most Bcap g per word; by the explicit global coarse margin in §1, even if every new slot fell in one word, all roles fit distinct actual owner slots at its population≥r0. Removed baseline slots only free capacity. The equal-core class restrictions therefore satisfy all local/probe rank-open hypotheses concurrently, with no conflicting owner reuse; all high and low coefficient probes are on one common genuine actual class tuple. Every lower high relation direction is repaired into linearly independent available low conormals; every upper low conormal is filled by actual selected projected probes. Together with central rank pivots the lower is independent and upper spans, at the exact ranks R+j and R+ceil(M e/D). For ℓ=0 both conclude the same perfect critical. Deleting/adding actual tangent blocks then gives every ordinary rank.

## 4. Explicit low-aspect core families realizing arbitrarily many nonintegral upgrade units

We now check that the strong new slot gate and actual critical with MANY upgrades can be achieved simultaneously, not merely a conditional abstract statement. Take any mixed cyclic/nonlinear appended system permitted by MultipleMoverArbitraryList with Bcap≤τ/2, m≥4, n_min≥4m, s≤2^m−1, and the two fallback pools of §1. Write K=H−2≥6. For a specified integer h≥2 (desired minimum extra-rank offset), put
    e=τK, S=6Kτ=6e,
and require the exact large-profile inequalities
    M≥12 h S(h+3), e≥5832 h (2^(m+1)−1).
These can hold for arbitrarily large h, for example m=5 and s=23 with all appended dimensions equal any sufficiently large integer n≥20: τ=n^5, M=n^18, H=23(n−1), and the available 18 extra axes fit the two disjoint 9-axis fallback pools, plus baseline roles may use the same physical axes with separate slots. The explicit earlier role gate Bcap≤τ/2 holds for their large mover/small support choice. Distinct nonlinear indicator supports available since s≤31. M/S and e grow without bound. No prime-power restriction.

Choose an integer x∈S Z in the closed interval [M/(12h),M/(6h)] such that M/(6x) is nonintegral. The interval length M/(12h)≥(h+3)S ensures at least h+3 multiples of S, whereas an integral value of M/(6x) can be any one of the h+1 integers h,...,2h, with at most one x for each. Hence such x exists (actually multiple). Set the positive low-aspect core slopes/intercepts as in the earlier LowAspect proof,
    α=2Kτ+τ+3, β=2Kτ−τ−3, γ=2Kτ,
    (a,b,c)=(αx+1, βx−1, γx−K), x=S t,
    r0=αβγ S t²+(−Kαβ−αγ+βγ)t.
Then D=Sx, N0=abc, D0=a+b+c−2, g=(D+e)/τ=K(6x+1), and τN0−e=D(τr0+1) by the exact polynomial coefficient identity proved in LowAspect. The actual global critical is now
    r*=R+M/(6x)
with h≤M/(6x)≤2h nonintegral. This gives at least h true additional high upgrades, and BOTH adjacent ordinary ranks, not the earlier R,R+1 restriction.

We verify all new capacity and genuine lower-core scope hypotheses without reusing that old small-mismatch condition. Because x≥(h+3)S≥K and D=Sx≥3000, the positive-core size bounds of LowAspect apply: all dims between D/4 and D/2, unique largest a, strict balanced (other−1 product larger than a), min≥161. Its exact CP0284 lower-only actual tangent independence theorem (commit 7239926c0fc68b49a6cee424e31526f08dbd4a53, classification SHA b3e0e5aa492afc816263b8a00c7947d37a10c10f2136f25d69f39e95ac9a716d; immutable source as cited in LowAspect) gives genuine independent core tangents at r0+2 as soon as the count fits. Indeed g/D≤2/τ, N0≥(D/9)^3, so r0≥D²/1458>0; then r0H≥2D≥2D0 and N0−(r0+2)D0=g+r0H−2D0≥0. Thus all three needed counts are genuine. Only this previously accepted strict balanced actual lower input is used.

We have g=K(6x+1)≥16 and e=τK≤g−2 since x≥S=6τK. The nonsingle internal target capacity is ample: H_x≤s n_max and hence H_x/τ≤2^m/(4m)^(m−1)≤1/4; H_b≤τ−1, so
    I≥(3τ/4−1)g−2H_b≥(5τ/8−1)g≥(τ+1)g/2≥ceil(D/2)+e=T.
Here g≥16 gives 2H_b≤τg/8, τ≥16^m≫12, and e≤g−2 gives last inequality. (The H_x bound uses first m basis dimensions chosen largest, as in MultipleMoverArbitraryList.) Finally Bcap g≤D and r0−Bcap g≥D²/2916 since D≥3000. Our x≥M/(12h) ensures D/M≥S/(12h)=e/(2h)≥2916(2^(m+1)−1). As T≤D, we conclude the exact multiple-path role margin
    r0−Bcap g≥D²/2916≥(2^(m+1)−1) M D≥(2^(m+1)−1)(M−1)T.
Thus the new large-mismatch theorem applies for every such x. This is a genuine low-aspect THREE-core family with arbitrarily many required rank-offset units; the overall appended product has no claimed uniform aspect ratio. All ordinary-rank conclusions remain within the exact code, path, true core and capacity gates, not general AOP.

## 5. Replay

The centered-rounding arithmetic lemma is independently checkable on a wide exact integer grid (pure integer prefix flux, exact lower/upper root counts, all slack/target inequalities). The separate explicit positive low-aspect profiles check existence of nonintegral x, actual CP0284 lower count gate, internal and fallback slot margins and rank offsets≥h for increasing h. No old tensor ranks or codeword witnesses rerun.

```python
#!/usr/bin/env python3
"""Centered signed integer path flux and positive multiple-upgrade gate replay."""
from fractions import Fraction
from math import prod
def flux(D,e,M,lower):
    j,l=divmod(M*e,D)
    k=[(2*i*e+D)//(2*D) for i in range(M+1)]
    x=[k[i+1]-k[i] for i in range(M)]
    assert all(v in [0,1] for v in x)
    slack=[0]*M
    if lower:
        if 2*l<D:
            slack[-1]=l
        else:
            last=max(i for i,v in enumerate(x) if v)
            x[last]=0
            if last==M-1:slack[last]=l
            else:
                slack[last]=D//2
                slack[last+1]=l-D//2
        assert sum(x)==j
    else:
        if l:
            if 2*l<D:
                assert x[-1]==0;x[-1]=1
            slack[-1]=D-l
        assert sum(x)==j+int(l>0)
    p=[0]
    for u,a in zip(x,slack):p.append(p[-1]+D*u-e+(a if lower else -a))
    assert p[-1]==0 and min(slack)>=0
    T=(D+1)//2+e
    assert max(map(abs,p))<=T
    for i in range(M):
        inc=max(p[i],0)+max(-p[i+1],0)
        assert inc+(slack[i] if lower else 0)<=T
    return x,p,slack
cases=0
for D in range(3,71):
    for e in range(1,(D-1)//2+1):
        for M in range(1,81):
            for lower in [False,True]:
                flux(D,e,M,lower);cases+=1
print(f"PASS: {cases} centered rounding lower/upper integer path profiles")
large=0
for m in [5,6,7]:
    pools=2*(1+(1<<(m+1).bit_length()))
    s=m+pools
    assert s<=2**m-1
    for n in [4*m,10*(4*m),101*(4*m)]:
        ns=[n]*m;qs=[n]*s;tau=n**m;P=n**s;M=P//tau
        H=s*(n-1);Hb=m*(n-1);Hx=H-Hb;K=H-2
        Bcap=s+sum(prod(ns[i+1:]) for i in range(m))+prod(v+1 for v in ns)-tau-1
        assert 2*Bcap<=tau
        e=tau*K;S=6*e
        for h in [2,10,50,100]:
            if M<12*h*S*(h+3) or e<5832*h*(2**(m+1)-1):continue
            lo=(M+12*h*S-1)//(12*h*S)
            hi=M//(6*h*S)
            # At most h+1 forbidden integer-ratio x values.
            t=lo
            while M%(6*S*t)==0:t+=1
            assert t<=hi
            x=S*t;assert M<=12*h*x and 6*h*x<=M
            al,be,ga=2*K*tau+tau+3,2*K*tau-tau-3,2*K*tau
            a,b,c=al*x+1,be*x-1,ga*x-K
            N0=a*b*c;D0=a+b+c-2;D=D0+H
            r0=al*be*ga*S*t*t+(-K*al*be-al*ga+be*ga)*t
            g=N0-r0*D
            U,V,W=sorted([a,b,c]);assert 161<=U<=V<W<(U-1)*(V-1) and W<=2*U
            assert D==S*x and tau*g-D==e and r0>0 and (r0+2)*D0<=N0
            T=(D+1)//2+e;I=(tau-1-Hx)*g-2*Hb
            assert 0<e<=g-2 and I>=T and r0>=Bcap*g+(2**(m+1)-1)*(M-1)*T
            star=Fraction(P*N0,D);R=P*r0+M;off=star-R
            assert off==Fraction(M,6*x) and h<=off<=2*h and off.denominator>1
            large+=1
print(f"PASS: {large} positive bounded-aspect profiles with multiple nonintegral upgrade units; exact capacity/core gates")
```

```
afa9fa6f9e25c5b294610ce9d43d820ce2480c1bfb39cf5d90efc81651244cf8  -
PASS: 190400 centered rounding lower/upper integer path profiles
PASS: 36 positive bounded-aspect profiles with multiple nonintegral upgrade units; exact capacity/core gates
```
