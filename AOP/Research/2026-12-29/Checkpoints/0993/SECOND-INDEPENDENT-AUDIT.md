# Independent audit: variable width arbitrary-ell neutral geometry and fixed ell3 V2 finite layout

2027-01-01. Independent review of authored source, exact integer checker and actual fixed-case layout. PASS for the literal ell3,t2,kappa2 case with V2, under accepted CP0806/CP0894/CP0948/CP0961 neutral/actual-transfer predecessors. No tensor-rank computation was attempted or represented by integer PASS. Does not independently certify the new proposal's separate t1/kappa1 cases or arbitrary failing prescribed formats.

## Immutable inputs and actual replay

Read and independently SHA256-checked full UTF-8 notes:
* AOP-ArbitraryEll-VariableWidths-FinitePhysicalGate-20270101.md 0eb502c73b4edacd7e59eddcc03949f4e6701785b8c59ad092459fb1e85ee96d.
* AOP-ArbitraryEll-FiniteChecker-V2-ExactCase-20270101.md e3cd39e52be926941165e63e529d722c7ba7b0982e7a9b98f8f9338361aa488e.
* AOP-ArbitraryEll-FiniteChecker-V2-ActualLog-20270101.md 23957388aeb6309320d5be325cbccab8e94df486e83927f203296f83841d370f.
* AOP-LowEll-OneTwo-ActualNeutralHom-20270101.md 1f7ff75e2d693e54b6048cc8f12e81594cf1671848adc9ae2df3c7e66a728e5a (CP0948).
* AOP-NeutralRadial-PhysicalTransfer-Lemma-20270101.md b4272e4b4cd253a4fcce51cccdd48af411590c8bd2c0dce1a33b4e593a978d55 (CP0894).
* CP0961 PROOF.md fetched actual Git branch content, the audited one-copy MDS/leftover-first theorem, source 065b75debac154a0dbca755488fc01affbe178c624ab89f1008a39653a61e293. Read its precise C0 row masks, universal ONE quotient and leftover complement induction; these are consumed, not replaced by full Hom.

Extracted V2 exact Python payload, verified SHA 152511bd8780d7d087446d82331fb5f96c6459a231143c1bc5c1689782002bf7. Ran directly under Python arbitrary-precision integers, pipefail, recomputed stdout SHA dde79be3b4b33268d022fb2e5881e944b49787afcae6e5baf0ded1b1bf88dfc6, exact byte identity with stored raw output, rc0, 102/102 true. Negative K=Kbridge=1 reproduced exactly five failing predicates (MAIN/LEFTOVER B-null labels, gamma labels, both reserve-bridge counts). Also original older V1 payload/trace verified byte exact, but final acceptance must use V2 (unused sigma+ F coordinate). No JSON number passed through binary64. Independent source below recomputes rank room, arithmetic, role/width counts, dense group use, local capacities and all case margins without importing author's verify function, rc0. The arithmetic certificates support actual geometric construction described next.

## Mathematical variable-width and arbitrary path checks

1. For prescribed dims, set q=M−Dh−e, g=G−q; dM−rD=dq−eG=−sigma. With p=d−e and m=e−ell p, d=(ell+1)p+m,e=ell p+m, and u=q−ell g, exactly mg−pu=eG−dq=sigma. t,n=divmod(p,m), kappa=g−tu gives m kappa=n u+sigma. For this actual fixed case room −1, so true upper rank (dM+1)/D, not an asymptotic or approximate rank. Positive q0,g0,c0 and all actual capacities verified. Width sums and S sector counts follow from actual projected tangent dimensions, not assumed ranks: C0 ordinary h plus quotient q0, E_w ordinary own (a+b+w−3)h_j plus external E replacements w(h−h_j), residual w−1. Thus s0+sum s_j=r, exactly one radial per original owner.

2. Width w≥4 own E matching: each actual own coordinate cell contributes entire E, each row or col off-center only that mark's E line; collisions at crossing cells max2 independent. Fresh special with A=e_a1+e_a2, B fresh, E line Ls adds common full E vector v in its two fresh-col cells and independent A coefficient α Ls in second; v∈L1 and v+αLs∈L2 force v=α=0 by three-line independence. Other A rows then vanish, and a B replacement has two cells one of which is not an old own matched cell and has at most two old lines, independent of Ls. Thus true ordinary tangent injects in addition. Width generalization valid with any4 independent lines (available for w≥4). On a no-match 2×2 tile avoiding support rows and special fresh col, decompose E using distinct row/col lines (≤4). Each present line loses its incident row or col, survives two cells in other row/col; unused lines survive all cells. Two actual pure AB points with cell coefficient ratio α_row β_col (all nonzero, row and col ratios distinct) give independent full E fibers in quotient: at the surviving two same-row or same-col cells their ratios differ, independent scalar coefficients; unused directions also at least two distinct. Thus real 2w rank per tile, not a fake coordinate count, and ≥4(w−2)≥8 independent actual coordinate pure reps in any no-match tile. Width 5/6 both satisfy these.

3. Ell-edge E path real adjacent-sum split marks map E^ell to direct sum E/L_v. Kernel exactly a linear relation of alternating vertex-line contributions, obtained recursively from endpoints. Ell+1 independent lines imply injectivity, coker w−ell−1>0, with dual rows λ on alternating endpoint sum. Donor singleton extra E kernel its own special line L_D independent of those receiver lines (w≥ell+2). Its movement to first endpoint consumes one actual E row. Missing first-path λ annihilates L_D (b*−1 dimensions); all later path rows use actual source first and specials last coefficient (−1)^ell. Because every special's possible raw target part is only its own line (normal/bridge mask zero), fixed raw identity fB=ell_core A on EVERY donor raw column follows exactly CP0948 §2. For ell3 sign is negative for all later terminal special movements, correct. Neutral derivation (CP0894) applies on each missing λ; literal source v, shifted ordinary lift v+n−n', independent true C0 radial n,n' pair, receiver's own unshifted or shifted v according target path. Shared neutral companion used once per lane, distinct x_D per donor. All moved-S copies accounted, whole owner movements (no independent replaced columns). Different paths' off-target row derivatives cancel by shifted lift, own missing lanes diagonal in actual λ evaluations; b_j* variable widths merely change evaluation-space dimension, can choose arbitrary actual E vector basis. Spare final probe E row sign (−1)^ell harmless nonzero. First direct E row and C0 portals handled separately before rescaling true prior chart as CP0948. This is a legitimate generalization of actual neutral identity, not invocation of unsupported larger Hom.

4. C0 path stars: center rows and columns distinct globally, each extra off-radial star has G0=a+b−2 coordinate cells; two distinct stars overlap exactly two cross cells, no triple intersection. Endpoint left quotas (ell−i+1)g0 and right G0−left, first plus c0 equals q0, each internal right(previous)+left(next)=q0, terminal q0. Both sides ≥2, so assign each overlap with prev star to right/far endpoint and next overlap to left/far endpoint; these four cells distinct in interior star. Remaining exact quotas can be completed arbitrarily. At any shared vertex no duplicate selected cell; by each physical coordinate the bipartite edge/vertex incidence graph is a forest (path), so the selected square matching unique; nonzero ±1 minor. Portal cells use distinguished donor row and unsafe B coordinates outside every path-edge star; all edge centers on safe columns distinct and rows not source rows. Multiple local donors use separate source rows. Hence no application outside coordinate-forest assumptions.

## Fixed V2 compressed literal layout: role/capacity audit

Actual prior C0/E parameter masks match CP0948 §3 and CP0961 §2–3: ordinary normals A_N and B_s_own=0; standard bridge B_N and A_r_own=0; own specials A_N with own B_s nonzero open; prior FIRST distinguished source row excluded from normals, allocated separately by B-null labels; source/edge F-zero and edge gamma(A)=0 (sum of reserve coordinates). All masks are linear-factor subspaces, with additional nonzero opens. In the C0 witness source/edge centers safe coordinate rows/cols, later actual θ_j nonzero is allowed by same masks (all reserve B s coordinates can be nonzero while F=0, A reserve nonzero with sum0); no fixed zero target coefficient masquerades as open. E own/E auxiliary witnesses use safe X nonreserved rows and B safe vectors satisfying all masks; specials' temporary safe B witness may be perturbed to actual own-s nonzero since that is an open, not an incompatible fixed coordinate. Thus these are witnesses of finite nonempty opens on the same fixed irreducible typed factor product, as in accepted predecessors; independent C0 and E choices are not assumed to be one literal fixed-coordinate tuple. The neutral derivative rank-minor witnesses live initially in C0 restrictions and actual E-line evaluation spaces (CP0948 §4), then intersect genuine E full-rank/direct-row opens. Outside-local neutral labels contribute actual common S only; global universal property is open in the full unrestricted labelled mark product as CP0961, not assumed simultaneous neutral deformations of the same owners in incompatible local collections.

- exact E widths 90481 blocks width5, last width6. h_j distribution (5,275915) =57895, (5,275916)=32586, (6,275915)=1. S sector sums and n_row,n_A0 positive. Every local special index0, next128 bridge labels, distinct prior-FIRST next128 B-null or donor cyclic repair and probe label groups; maximum 256 restricted matched labels, fewer than h_j−1 and available safe cols. Donor repairs and E probes target j mapped to other owning block j+1 cyclic (so B_s-own mask preserved), F probes balanced by f mod B. LEFTOVER ≤2 F probes allocated block0, no label conflict. Main / leftover separate local witnesses use true same owner assignments fixed within each, different local witness choice later justified by open intersection.
- Main B transformed coordinate groups (repair+b*) actual f_s and f_s+f_p give independent basis, one nonzero reserve covector per group; F list and direct P disjoint, occupied g0 exact. Leftover groups max(1,repair), full t P lists and F disjoint. Safe B 2736342 and 1826798, each enough all Tloc centers, all restricted matches, all-safe tile scheme. A reserve 3 rows, source rows distinguished; Tloc center rows (including donor source), next2 per donor neutral rows, special filler row, all distinct. Safe filler rectangle excludes all center rows/cols, neutral rows and special filler row, hence does not intersect stars, neutral pairs, F or special cells. Retained H0 includes Nstar+3c0+B+fill forced sites, all disjoint across these categories; H0 ample. Complete from X×B excluding named neutral cells and centers, checked enough. S0 complement pure fills, neutral pairs replace coordinate directions (basis transformed B still independent), enough outside labels, radial count exact. Main 1 donor's repair+probe pairs, leftover36 donors' repair pairs share one companion per lane, distinct noncenter x_D.
- Dense main row: annihilator constraints u−kappa=1000027 split as 909546 and90481; true L_alpha dims90483 and909548. K*=generic genuine 2-plane with MDS coordinate evaluation (any2 independent), independent restrictions of every pair reserve-group covectors (disjoint nonempty supports), finite open. Then any two allowed H_j=L_alpha∩ker f_sj hyperplanes sum L_alpha. Taking lex first dim L_alpha B-null labels uses ≤128 per owner block, at least 707 or7106 groups, and 128<dim L_alpha. Rado single-group capacity and two-or-more groups spanning L prove actual pure representatives independent. Remaining B-null labels each row job forbids ≤one reserve group, at most B-second-axis=4645920 jobs; K*block_count−dim L_alpha≥B+K, so greedy actual additional jobs valid. LEFTOVER no dense row needed; same B-null inequality enough. Normal other-row/fill labels masks exactly differ only forbidden B reserve target, source row already handled.
- F gamma-null jobs: each of two independent reserve-plane gamma-zero lifts per F column uses a standard bridge owner whose forbidden reserve row is its omitted row, allocate two distinct row-group types; each group Kp*#blocks≥c0. Other reserve coordinate jobs each forbids one row group, after subtract all2c0 mandatory jobs minimum eligibility ≥3(Tloc+c0), conservative total bound (reserve star entries ≤3Tloc and F reserve width3c0). Greedy actual allocation. Remaining bridge/B-null role labels can use distinct reserved safe filler; donor roles all used except sigma+ extra unused map mode still has legal F coordinate. Remaining normal labels enter coordinate basis jobs; each target group forbids only own-owner group, ≤a Lcols_j jobs, available h−maxpre−max h_j ample; two or more target groups collectively see all eligible labels. Exact total jobs=remaining labels by actual C0 h-dimensional fill. Hall holds, no per-slot owner reuse.
- For each E block and slot, allocate restricted matched labels to safe distinct cols first, all remaining own matches across distinct X rows and unused cols excluding own s. Use first two matched X rows for fresh special; remove them from available tile rows, safe cols exclude own s. Pair remaining rows/cols. Removing tiles touched by h_j−1 matches loses at most that number, so uniform tile lower bound valid. Reserve ceil((vloc−1)h_j/8) disjoint safe no-match tiles for simple radial labels of other local slots (8 actual reps/tile proved), then every external ordinary E replacement fiber uses remaining safe tiles ≤2/tile, all factor masks hold there. No Hall dependence between distinct reserve exclusions because using only safe cols; outside labels independently varying in typed product. Neutral row r_j fill n_row=w(b−1)−(h_j−1) exactly, since own matched column contributes its own line there, external aux and other simple radials all X, fresh target holds own special line; never fill target. Remaining s_j−vloc*h_j−n_row pure neutral radials A_rj=0 fill independent residual complement because allowed pure products span it; true residual only target w−1. This accounts for whole S_j and bare E owner tangent.
- Final global donor roster n=71 spares, L=500014 main donors per spare, leftover36; t=2 prior paths each. True residual per donor kappa=2 after actual repair. Tails one row each, 71 distinct original F rows, and 72 modes including unused upper one; V2 c0≥72 (909546) correctly supplies extra globally distinct F index for unused mode. Actual leftover F probes unshifted and spare terminal fills all these literal own-row cells, each moved into one designated spare with masked A-tilt, producing private derivative pivots into chosen 71-row projection; all other output entries allowed as CP0961. Residual actual main probe count one per true output and MDS K* gives universal ONE quotient property by CP0961 proper Grassmann argument, unchanged by variable width since actual E-line eval blocks fill every b*_j. Main-leftover global complement induction consumes actual projected image first, then actual arbitrary κ quotient per selected spare chunk, not assumed coordinate-isolated images. Upper r full via CP0806 true physical first-order, delete one owner with nonzero relation coeff (upper raw excess exactly1) for lower r−1; monotonicity all ordinary ranks.

Therefore concrete V2 case meets literal independent geometric premises and exact integer/role checks for the stated variable-width one-copy neutral theorem. Scope only this fixed case and audited t≥2,kappa≥2 arbitrary-ell extension under all exact layout conditions; do not apply a checker that fails them, do not count t1/kappa1 without their own audits, and no claim all AOP. The enormous ambient tensor is not explicitly constructed; actual theorem is proved via finite capacity and algebraic rank-open witness, with exact input/output preservation.

## Independently written exact integer/role replay

```python
# Independent exact integer/capacity reconstruction, no author checker import.
from collections import Counter
from math import ceil
A,B,C,d,r=3901940,4645920,452412,319509554,7976675389740034687
ell=3; K=128; Kp=128
D=d+A+B+C-3; M=A*B*C; room=d*M-r*D
assert room==-1
G=D-d; h,e=divmod(r,d); q=M-D*h-e; g=G-q
p=d-e; m=e-ell*p; u=q-ell*g; t,n=divmod(p,m); kap=g-t*u
assert (ell,t,kap,n,u)==(3,2,2,71,1000029)
assert r==(m+(ell+1)*p)*h+m+ell*p and m*kap==n*u+1
nb,rem=divmod(C-1,5); W=[5]*(nb-1)+[5+rem]
assert 1+sum(W)==C and rem==1
Hj=[h//nb+(j<h%nb) for j in range(nb)]; assert sum(Hj)==h
Z=[w-ell-1 for w in W]; reps=[t*z-1 for z in Z]
LE=sum(Z); c0=u-LE; G0=A+B-2; q0=q-sum(w-1 for w in W)
g0=G0-q0; H0=h+q0; s0=A*B-H0
Sj=[w*A*B-(A+B-3)*hj-w*h-(w-1) for w,hj in zip(W,Hj)]
assert s0+sum(Sj)==r and c0==(ell+1)*q0-ell*G0 and g0==t*c0+sum(reps)+kap
print("root",D,room,"h,e",h,e,"q,g",q,g,"m,p",m,p)
print("widths+h distribution",sorted(Counter(zip(W,Hj)).items()),"s0",s0)
# Check all edge-star quota arithmetic independently, portal plus middle capacity.
left=[(ell-i)*g0 for i in range(ell)]
right=[G0-v for v in left]
assert min(left+right)>=2
assert left[0]+c0==q0 and right[-1]==q0
assert all(right[i]+left[i+1]==q0 for i in range(ell-1))
print("path quotas",left,right)
# Dense annihilator: choose block-labels lex, at most K per block; each
# is a genuine reserve hyperplane, any two sum L, so this is exact Rado gate.
remaining=u-kap; dims=[]
for _ in range(t):
    take=min(c0,remaining); remaining-=take; dims.append(u-take)
assert remaining==0
for dim in dims:
    blocks=(dim+K-1)//K
    assert blocks>=2 and blocks<=nb and K<dim and K*nb-dim>=B+K
print("dense dims/blocks",[(x,(x+K-1)//K) for x in dims])
# Actual residue-tail modes, spare F rows all distinct, including unused donor.
L,tail_per=divmod(u,kap); tails=n*tail_per; leftover=(tails+1)//kap
assert n*L+leftover==m and kap*leftover==tails+1 and c0>=tails+1
print("global",n,L,leftover,"tail incl unused",tails+1)
# Explicit role labels own-group cyclic and F owner mod nb.
Fown=Counter(i%nb for i in range(c0))
rowgroups=Counter(j%3 for j in range(nb))
assert min(rowgroups.values())*Kp>=c0
for ismain in (True,False):
    donor=1 if ismain else leftover
    vloc=1+(ell+1)*(t+1) if ismain else donor*(1+(ell+1)*t)+n*(ell+1)
    Tloc=1+ell*(t+1) if ismain else donor*(1+ell*t)+n*ell
    cols=[reps[j]+Z[j] if ismain else max(1,reps[j]) for j in range(nb)]
    Ptot=t*c0-(u-kap) if ismain else t*c0
    occupied=sum(cols)+c0+Ptot
    if ismain: assert occupied==g0
    safe=B-occupied
    X=A-3-donor
    # Each role count physically lives in different owner block than its target.
    Droles=[reps[(j-1)%nb]+(Z[(j-1)%nb]+Fown[j] if ismain else kap*(j==0)) for j in range(nb)]
    roles=[Kp+max(K,v) for v in Droles]
    assert max(roles)<=safe and all(1+rj<=hj for rj,hj in zip(roles,Hj))
    assert max(Hj)-1<=min(X,B-1) and min(Hj)-1>=2
    # Independent neutral X-pairs, and one shared companion per lane in leftover.
    nrx=sum(reps)+LE if ismain else donor*sum(reps)
    nr=2*nrx if ismain else (donor+1)*sum(reps)
    star=Tloc*G0-2*(Tloc*(Tloc-1)//2)
    fill=(Kp+K)*nb
    rowfree=A-3-Tloc-2*donor-1
    assert rowfree>=0 and safe>=Tloc
    assert rowfree*(safe-Tloc)>=fill
    assert H0>=star+3*c0+nb+fill and X*B-nrx-Tloc>=H0 and s0>=nr+Tloc
    # Two distinct allowed reserve gamma job groups, then all remaining jobs.
    eligible=min(Kp*(nb-rowgroups[i])-2*c0 for i in range(3))
    assert eligible>=3*(Tloc+c0)
    # Each target group forbids at most its owner labels; all remaining group jobs <= A*cols[j].
    pre=nb+Kp*nb+max(K*nb,sum(Droles))
    assert h-pre-max(Hj)>=A*max(cols)
    for (w,hj),cnt in Counter(zip(W,Hj)).items():
        tiles=((X-2)//2)*(safe//2)-(hj-1)
        simple=((vloc-1)*hj+7)//8
        assert tiles>=simple and 2*(tiles-simple)>=h-hj
        nrow=w*(B-1)-(hj-1)
        sj=w*A*B-(A+B-3)*hj-w*h-(w-1)
        assert nrow>=0 and sj-vloc*hj-nrow>=0
    print("MAIN" if ismain else "LEFTOVER",vloc,Tloc,"safe",safe,"forced",star+3*c0+nb+fill,
          "rowfree",rowfree,"gamma margin",eligible-3*(Tloc+c0),"max role",max(roles),
          "hall margin",h-pre-max(Hj)-A*max(cols))
print("PASS exact integer/role lower capacities; not tensor rank calculation")
```

Actual exit code 0:

```
root 328509823 -1 h,e 24965373616 248507423 q,g 7000209 2000060 m,p 35501030 71002131
widths+h distribution [((5, 275915), 57895), ((5, 275916), 32586), ((6, 275915), 1)] s0 18103129072904
path quotas [5728734, 3819156, 1909578] [2819124, 4728702, 6638280]
dense dims/blocks [(90483, 707), (909548, 7106)]
global 71 500014 36 tail incl unused 72
MAIN 13 10 safe 2736342 forced 111461002 rowfree 3901924 gamma margin 3173328 max role 256 hall margin 24922334126
LEFTOVER 608 465 safe 1826798 forced 4000520722 rowfree 3901399 gamma margin 3171963 max role 256 hall margin 24930138006
PASS exact integer/role lower capacities; not tensor rank calculation
```
