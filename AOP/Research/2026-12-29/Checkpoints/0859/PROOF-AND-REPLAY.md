# Global between-fiber unit-mismatch ranks on arbitrary appended lists, via parity cross motions and two Schur steps

PAPER theorem. Extends UnitMismatchBezoutLine beyond its one inactive factor: arbitrary many heterogeneous appended factors, d≥3 active width, every reduced rational core density t/d (including t=d−1 dense highs), both signed unit mismatches, both true adjacent ordinary criticals. Cross-plane flows use actual parity-switch one-step motions with no shield donors and an exact projected cross rank map. Residual within-plane transfers use the earlier privacy-free first-order block theorem AFTER restricting the true kernel and quotient by cross probes; a second Schur step combines them on the SAME actual central tuple. This is a genuine cross-plane mixed-sign construction, not separate conditional local ranks. It is not unrestricted AOP, arbitrary full sizes or general mismatch. No Lean/H3 change.

## 1. Arbitrary appended list and exact skew elementary core

Fix active physical factor d≥3, any t with 1≤t<d and gcd(d,t)=1, and any nonempty list of OTHER actual appended factors q_1,...,q_s≥2. Their product is M=∏q_i, total parameter Hperp=Σ(q_i−1), H=d−1+Hperp. All q_i remain arbitrary heterogeneous integers. Choose a_0∈{1,...,d−1} with t a_0≡1 mod d and z_0=(t a_0−1)/d. For either e∈{+1,−1} and any integer w≥H+M+2, define
    a=a_0+d w, z=z_0+t w,
    b=d z(a+H−2)−t z−e, L=a+b−2, E=L+H,
    r0=ab−E, c=r0+z.
Exactly the Bezout argument of UnitMismatchBezoutLine gives
    d z−t a=−1, N0=abc, D0=L+c, D=D0+H=ab+z,
    g=N0−r0D=E z, d g−tD=e.
Therefore the true FULL product critical equals
    r*=Md N0/D=R+M e/D, R=M(d r0+t).

We record explicit simultaneous inequalities for cross residual paths:
    D>M, g−H≥M, D0−g≥M, r0≥D−g+M.
Indeed a≥d w, z≥w, H≥2 and 1≤t<d imply
    b≥w(d²w−(d−1))−1≥d w²
(the last follows from (d−1)w(dw−1)≥1). E=L+H≥a+b, so g=E z≥d w²≥H+M. D≥ab≥d²w³>M. From d g=tD+e,
    D0−g=(1−t/d)D−H−e/d≥D/d−H−1≥w−H−1≥M.
Also
    r0−(D−g)=(z−1)E−z≥z−2≥w−2≥M
because E≥2,z≥2. Thus r0>0; c=r0+z positive. These are explicit sufficient inequalities, not a choice of an asymptotic unverified threshold.

All actual core own counts up to r0+2 satisfy p≤c and p≤ab−L (z≥2,H≥2), hence the elementary independent last-coordinate three-core tangent argument again gives genuine independent p full core tangents: each last-coordinate slice has p pure AB radial arms and each occupied slice adds its L extra true AB tangent quotient directions independent since p−1≤ab−L−1; common actual opens meet. No CP0284 or other core-rank theorem is invoked.

Since D>M, 0<M/D<1. The exact true ordinary ranks are R,R+1 when e=+1, or R−1,R when e=−1. We will prove both, including all between-fiber residuals. The ratio g/D=t/d+e/(dD) tends toward the arbitrary reduced rational from the signed side, nonperfect at every chosen core.

## 2. Parity-switched true populations and exact fiber imbalances

Coordinate words are (j,f), j one of d active labels and f an actual tuple of inactive labels on the q_i factors. Parity of f is sum of its ordinary representative integer labels mod2. Choose two distinct designated switching active labels A,B. Fix t−1 COMMON HIGH active labels and d−t−1 COMMON LOW active labels among the remaining d−2. There exists at least one common label C (either common high or common low), since d≥3; fix any such C as the cross-mover label. This includes t=d−1 (no common lows needed, choose a common high), and t=1 (choose a common low). The case d=2 with multiple inactive factors is NOT covered by this parity proof (the earlier single inactive Bezout line proof remains valid separately).

Baseline population: every fiber has t High-label words with r0+1 owners (common highs plus A if parity even or B if odd), all other label words r0. The true central gap at a word with indicator x∈{0,1} is
    G_w=g−D0 x_w−Σ_neighbor x_v.
By §1, if x_w=0, true G_w≥g−H≥M>0; if x_w=1, true relation kernel dim ≥D0−g≥M>0. Thus label statuses are genuinely the true kernel/cokernel signs in EVERY word, even after any of the single exceptional modifications below. Also high relation dimension is always ≤D−g since no owner count exceeds r0+1. This exact bound will ensure cross/within physical slots.

Write actual fiber total population R_f=d r0+t_f. As proved in PrivacyFreeActivePlane, actual sum of central gaps of a fiber is
    S_f=dN0−(D0+d−1)R_f−Σ_(f' Hamming neighbor f)R_f'.
It uses actual same-fiber active arms and true neighboring inactive radial replacements only. At baseline t_f=t everywhere, S_f=d g−tD=e identically, independent of parity status changes. Put Aline=D0+d−1; baseline D=Aline+Hperp.

If e=+1, actual lower R is baseline (all S=1). For upper R+1 choose a single exceptional fiber f0 and upgrade its other SWITCHING label (formerly low) from r0 to r0+1, giving BOTH A,B high there. Its S_f0=1−Aline, every inactive-neighbor fiber has S_f=e−1=0, all other f≠f0 have S_f=+1.

If e=−1, actual upper R is baseline (all S=−1). For lower R−1 downgrade f0's one switching HIGH label from r0+1 to r0, giving BOTH A,B low there. Its S_f0=Aline−1, every inactive-neighbor fiber has S_f=e+1=0, all other f≠f0 have S_f=−1. Common high/low labels, INCLUDING fixed C, remain unchanged everywhere.

For the exceptional tuples the total count R±1 is correct. There are Btot=M−1−Hperp fibers nonneighboring f0 (the inactive graph degree Hperp), exactly Btot distant unit imbalances of size1. The exceptional opposite surplus/capacity Aline−1 exceeds Btot by D−M>0. The problem is genuine between-fiber mixed signs; they cannot all be closed by independent within-fiber ranks. We now give an integral inter-fiber path transfer and establish its actual geometry.

## 3. Hamiltonian parity path and real global flow with bounded role loads

The product of inactive label intervals {0,...,q_i−1} admits a Hamiltonian path beginning at the all-zero tuple f0, with each consecutive pair differing in ONE coordinate by exactly +1 or −1. Inductively concatenate layers for the next coordinate, alternately running the previous path forward and backward; at a layer boundary the previous tuple is the shared endpoint and the new coordinate increments by1. Thus every consecutive step flips parity, for arbitrary unequal q_i. Number path f_0,...,f_(M−1), with exceptional fiber first. Let b_i=1 if i>0 and fiber is NOT an inactive Hamming neighbor of f0, otherwise b_i=0. Then Σ b_i=Btot.

For e=+1 upper exceptional tuple, along consecutive edge f_i→f_(i+1) send cross amount p_i=Σ_(h>i)b_h. For e=−1 lower exceptional tuple reverse all these edges with the same p_i. Each p_i is an integer in [0,M], and at every nonroot fiber incoming minus outgoing in upper equals b_i; lower outgoing minus incoming equals b_i. The exceptional fiber sends Btot at upper, receives Btot at lower, leaving its actual opposite surplus/unused capacity D−M accordingly. Thus global exact signs are balanced.

For each directed cross edge choose its source's parity switching HIGH label a_s (at f0 upper, use its original parity-high, not newly upgraded other label). Send from the word with that label in the source fiber to the SAME active label in the recipient fiber. It is genuinely LOW there because parity flips, including at exceptional lower recipient which has both switching labels low. Each cross unit changes precisely one actual INACTIVE coordinate j and no active coordinate. High/low exact capacities ≥M ensure per-edge amounts fit a single switching word. Each fiber has at most one outgoing cross edge and at most one incoming edge, and its incoming target label is its opposite switching low, not the outgoing switching high. The exceptional fiber only sends or only receives. Thus no source/target capacity overrun at any word from cross obligations.

After assigning all cross units, remaining high supply and low demand in each fiber have difference (demand minus supply) S_f+outgoing_f−incoming_f. This is zero at nonexceptional fibers by the path balance, ≤0 at exceptional upper and ≥0 at exceptional lower by D>M. For baseline lower e+ and upper e− no cross units are needed and all fibers have same correct sign. The remaining local transportation inside each actual d-line is complete bipartite between highs and lows (differ only active axis), so choose integral local flows by greedy fill: upper fills ALL actual lows globally; lower uses ALL actual high relations globally. This describes the FULL assigned flow on the original central true dimensions, before any deformation.

Actual owner role allocation: for cross units assigned from source fiber f, use distinct owners at (C,f), i.e. the fixed common label in that SAME fiber. This is an off-moving actual ACTIVE-coordinate neighbor of its switching-high source. It is distant from the cross target (both active label and inactive edge differ). There are ≤M such cross slots in that word because at most one outgoing path edge per fiber. For within-fiber flows choose fixed +1 cyclic shift on ONE chosen inactive factor. For each high source all its within-unit movers at the shifted word, same active label. This word differs in one inactive coordinate from source, and distance2 from each target. Shift is a permutation on all words, so each physical mover word receives at most one source's within-flow owner demand≤its high kernel≤D−g. It may also receive the M cross slots (if C is common high), but actual minimum population r0≥D−g+M proved in §1 covers BOTH simultaneously. Allocate distinct actual owner indices in each word; all roles globally distinct. This also handles exceptional changed populations. No duplicate labels or donor roles needed.

Every assigned source direction corresponds to a distinct literal incoming radial coefficient (its chosen off-motion neighbor's replacement arm) with selected count≤true kernel dimension. Every assigned target pure core radial is that of its distinct chosen mover at distance2 (so outside its true local neighborhood), with count≤true low conormal. The elementary generic core probe theorem supplies all selected coefficient and radial probe independence SIMULTANEOUSLY at ONE actual generic central tuple. Importantly it includes ALL cross and within choices jointly, not two different core witnesses.

## 4. Exact global cross projected derivative, no cross spill and no plane privacy assumption

For every cross mover u=(C,f) change only the physical inactive edge axis j to the recipient-fiber label. Its terminal word u'=(C,g) preserves the same common active label C. The actual derivative of a moving owner's core columns lies at u', and its replacement arms on j derivative are zero as before. Every other inactive replacement arm derivative preserves active label C as well. There are two cases:

* If C is a COMMON HIGH, u' and every word of label C is genuinely high (or in any event no low), by the exact sign bound. Thus every projected derivative contribution of its own core columns AND inactive replacement arms to low cokernels is zero. Their central coefficients may occur in other high kernels, but cannot produce spill into any low.
* If C is a COMMON LOW, mover's own word and ALL words with its active label are genuinely LOW. Thus its own core columns and every inactive replacement arm lie in central words with zero true kernel, so they occur in NO central high relation. Even if their derivatives land at lows, they cannot contribute to the kernel→cokernel derivative. j replacements remain zero.

In both cases its actual ACTIVE-axis replacement arms are the only remaining possible moving columns in central high relations with low derivative output. Such an arm replaces C by some label a at source fiber f. If that source word is high, its derivative lands at the same active label in recipient g. Across EVERY directed cross edge the only label that is high at f and low at g is the chosen switching HIGH label (common highs stay high, common lows never source; exceptional first/last edge checked explicitly in §3). Therefore precisely the designated active-axis incoming arm can produce a projected radial at a true low, and it produces exactly its actual assigned pure radial in the target cokernel. All other arms' projected derivatives on the true global central kernel to low cokernel vanish. This is a literal derivative calculation, not an assumed block privacy condition or fictitious source restriction. It is why choosing a common high works for very dense t=d−1, instead of requiring a common low.

Let K=ker A(0), Q=coker A(0) on the one fixed actual tuple. All cross moves have amplitude1. Their exact projected derivative is
    B_C=E_C C_C,
where C_C maps K to the chosen CROSS designated incoming coefficient coordinates and E_C embeds those coordinates as the chosen independent CROSS target projected radial vectors in Q. From §3, C_C is surjective and E_C injective. Thus rank B_C=n_C (number of cross units), with
    K_C=ker B_C=ker C_C, Q_C=Q/Im B_C=Q/Im E_C.
Both decompose by the original word and hence by inactive fiber, as C_C is a direct sum of local selected source functionals and Im E_C a direct sum of local selected target radial spans. The remaining WITHIN assigned coefficient map restricted to K_C is onto all n_I within coordinates: the FULL combined cross+within coefficient map was onto, so prescribe cross coefficients exactly0 and arbitrary within. The remaining within projected target radials are independent in Q_C: the FULL combined cross+within probe lists were independent in each target, so quotienting by the cross spans leaves the within vectors independent. These are exact consequences on the SAME actual pure-label tuple, not a second local generic tuple chosen after cross repair.

## 5. Residual within-fiber block rank and two successive Schur perturbations

For the assigned within-fiber movers, let B_I(λ) be their projected first derivative on the original central K→Q with independent amplitudes λ. They move only the actual active d-axis. By the previously proved PrivacyFreeActivePlane exact derivative tags, this map preserves original inactive fiber blocks for EVERY λ. Therefore its induced restriction/projection
    B_Ibar(λ): K_C → Q_C
also preserves the same fiber blocks, since those residual spaces split by fiber as explained above.

For any particular fiber independently, set amplitudes of within movers designated to OTHER fibers to zero and its own amplitudes to1. Each of its selected within movers is off that fiber by a single inactive coordinate and has only its designated incoming arm in the fiber; its other actual contributions are elsewhere. Thus on this fiber's residual K_C/Q_C the specialized B_Ibar is exactly the selected within rank-one flow sum, with coefficient/probe maps onto/independent by the joint cross+within rank result of §4. Consequently a minor of order the number of within units in that fiber is a nonzero polynomial in the COMMON λ. All fiber minors can be simultaneously nonzero because their product is nonzero. Choose one actual amplitude vector with rank B_Ibar≥n_I. No other-plane within spill is falsely assumed absent at that final choice.

Now use the elementary Schur rank perturbation lemma twice, at two distinct levels.
First, for the linear map family on the CENTRAL exact kernel/cokernel
    B(η)=B_C+η B_I(λ),
at η=0 the rank is n_C, and the induced derivative on its actual kernel K_C and cokernel Q_C is B_Ibar of rank≥n_I. Constant rank pivot elimination as in the usual Schur lemma implies rank B(η)≥n_C+n_I for some (generic nonzero) scalar η. This is only a rank step on the true first-order projected linear maps, not an invented physical coefficient matrix.

Second, implement the corresponding REAL physical owner curves with common deformation parameter t: every designated cross mover has its inactive motion amplitude1, every distinct within mover has its active motion amplitude ηλ_u. All are genuine physical single-axis motions, distinct actual owners by §3. The projected first derivative of the ACTUAL full tangent family A(t) on its exact central K→Q is exactly B_C+η B_I(λ) by linearity (own-core derivatives, j replacement zero, other arms are the actual ones already calculated). The true central rank pivot Schur lemma now gives
    rank A(t) ≥ rank A(0)+n_C+n_I
for some sufficiently small actual complex nonzero t. Thus both projected-rank combinations are realized in one genuine moved owner tuple, not two incompatible perturbations. Upper assignment filled every true low, so actual ambient spans; lower assignment used every true high relation direction, so all actual full tangent columns independent. These proofs occur at the true R,R±1 ordinary ranks of §1. Deleting/adding actual independent/full-span blocks yields ALL ordinary ranks of the full format (a,b,c,d,q_1,...,q_s).

## 6. Scope and unresolved pieces

This extends the unit-mismatch result to genuinely arbitrary many mixed appended dimensions (at least one inactive), with any d≥3 and coprime 1≤t<d, both e signs, exact nonperfect adjacent ordinary ranks, and dense t=d−1 included using a common HIGH mover label. The true core is the explicit skew elementary independent family. It removes the between-fiber same-sign requirement by an actual global cross plus residual-within composition, not merely a planning flow. It does not assert all arbitrary already specified full formats, other mismatches, low-aspect core or d=2 multiple inactive factors; a general ratio/mismatch theorem outside this constructed sign/slot pattern remains unresolved.

## 7. Replay

Exact integer checks of signed unit-mismatch core threshold and generic own counts; actual parity Hamilton path changes; actual central sign and per-fiber gaps after exceptional upgrade/downgrade; exact cross flow and remaining within capacities; global distinct owner-slot loads; projected cross label privacy/nonspill via the common-low and common-high cases, including dense t=d−1. These are arithmetic/label checks of the symbolically proved theorem, no prior tensor ranks or old width witnesses recomputed.

```python
#!/usr/bin/env python3
"""Unit mismatch parity path, true gap, cross/within flow and actual slot checks."""
from itertools import product
from collections import Counter
from fractions import Fraction
from math import gcd,prod
def path_for(qs):
    path=[()]
    for q in qs:
        path=[p+(j,) for j in range(q) for p in (path if j%2==0 else path[::-1])]
    return path
def change(f,h,a):return f[:h]+(a,)+f[h+1:]
def hd(f,g):return sum(a!=b for a,b in zip(f,g))
def neighbors(f,qs):
    return [change(f,h,a) for h,q in enumerate(qs) for a in range(q) if a!=f[h]]
cases=0;cross_checks=0
for d in range(3,16):
    for t in range(1,d):
        if gcd(d,t)!=1:continue
        a0=pow(t,-1,d);z0=(t*a0-1)//d
        for qs in [(2,),(2,3),(3,4),(2,2,3),(2,3,2,2)]:
            path=path_for(qs);M=prod(qs);Hp=sum(q-1 for q in qs);H=d-1+Hp
            assert len(set(path))==len(path)==M and path[0]==(0,)*len(qs)
            assert all(hd(f,g)==1 and (sum(f)-sum(g))%2 for f,g in zip(path,path[1:]))
            root=path[0];w=H+M+2
            a=a0+d*w;z=z0+t*w;C=2
            for e in [-1,1]:
                b=d*z*(a+H-2)-t*z-e;L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
                D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
                assert d*g-t*D==e and D>M and g-H>=M and D0-g>=M and r0>=D-g+M
                assert r0+2<=min(c,a*b-L)
                R=M*(d*r0+t);star=Fraction(M*d*N0,D)
                assert star==R+Fraction(M*e,D)
                for lower in [False,True]:
                    high={f:{sum(f)%2,*range(2,t+1)} for f in path}
                    exc=(e>0 and not lower) or (e<0 and lower)
                    if exc:
                        if e>0:high[root].add(1)
                        else:high[root].remove(0)
                    pop={(f,j):r0+int(j in high[f]) for f in path for j in range(d)}
                    gaps={}
                    for f in path:
                        for j in range(d):
                            incoming=sum(pop[f,k] for k in range(d) if k!=j)+sum(pop[ff,j] for ff in neighbors(f,qs))
                            G=N0-D0*pop[f,j]-incoming;gaps[f,j]=G
                            assert G<=-M if j in high[f] else G>=M
                    assert sum(pop.values())==R+(e if exc else 0)
                    assert (sum(pop.values())<star if lower else sum(pop.values())>star)
                    demand={u:max(G,0) for u,G in gaps.items()}
                    supply={u:max(-G,0) for u,G in gaps.items()}
                    load=Counter()
                    if exc:
                        bq=[int(f!=root and hd(f,root)>1) for f in path];assert sum(bq)==M-1-Hp
                        for i in range(M-1):
                            p=sum(bq[i+1:])
                            if not p:continue
                            f,ff=(path[i],path[i+1]) if e>0 else (path[i+1],path[i])
                            lab=sum(f)%2
                            assert lab in high[f] and lab not in high[ff]
                            assert high[f]-high[ff]=={lab}
                            assert (C in high[f])==(C in high[ff])==(t>=2)
                            # Common-low mover: no central high kernel in own or inactive-arm words.
                            # Common-high mover: terminal own and inactive-arm words have no low cokernels.
                            if C in high[f]:
                                assert gaps[ff,C]<0 and all(gaps[hhh,C]<0 for hhh in neighbors(ff,qs))
                            else:
                                assert gaps[f,C]>0 and all(gaps[hhh,C]>0 for hhh in neighbors(f,qs))
                            supply[f,lab]-=p;demand[ff,lab]-=p;load[f,C]+=p
                            assert min(supply[f,lab],demand[ff,lab])>=0
                            cross_checks+=1
                    # Actual complete within-line greedy flow after cross reservations.
                    for f in path:
                        for j in range(d):
                            for k in range(d):
                                n=min(supply[f,j],demand[f,k])
                                if n:
                                    assert j!=k
                                    u=change(f,0,(f[0]+1)%qs[0])
                                    load[u,j]+=n;supply[f,j]-=n;demand[f,k]-=n
                    assert (sum(supply.values())==0 if lower else sum(demand.values())==0)
                    assert all(n<=pop[u] for u,n in load.items())
                    cases+=1
print(f"PASS: {cases} signed exceptional rank profiles, {cross_checks} actual parity cross edges, both flow saturations and distinct mover slot bounds")
```

```
65e92be9d82c0a75816ab0527b4bc7e3e07e45612e487ef415f724f449c3b9f2  -
PASS: 1400 signed exceptional rank profiles, 6720 actual parity cross edges, both flow saturations and distinct mover slot bounds
```
