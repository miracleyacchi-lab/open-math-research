# All-binary appended lists: signed unit-mismatch ranks using square-guard dual channels

PAPER addendum closing the previously excluded ALL-BINARY appended-list case of the constructed unit-mismatch density families. Uses two true binary guard factors when there are at least four appended factors, and a separate three-appended-factor binary case. Combines actual cross derivative with residual within-active-plane flow by exactly the two Schur steps of GlobalParityCrossUnitMismatch. Thus the unit-mismatch construction permits arbitrary preassigned appended lists of at least two factors (when the chosen main physical denominator d≥3 use earlier parity theorem; d=2 with nonbinary guard use BinaryGuardUnitMismatch; all binary use this addendum or single-inactive line). These are constructed explicit skew core families, not arbitrary preassigned full-format AOP. No Lean/H3 change.

## 1. Square guard, elementary actual core and true criticals

Use actual appended factors: one main binary axis, TWO further true binary guard axes, and a nonempty list of passive factors (permitted arbitrary sizes≥2, in particular all binary). This is at least four appended factors. Guard labels are the actual physical pairs k∈{00,01,10,11}; no fused tangent rank assumption. Passive product M, degree Hperp, H=3+Hperp; active plane has 8 actual main-binary/guard words. Choose e=±1 and any integer w≥H+4M+2. Use elementary Bezout core for d=2,t=1 as before:
    a=1+2w, z=w, b=2z(a+H−2)−z−e,
    L=a+b−2, E=L+H, r0=ab−E, c=r0+z.
Exact N0=abc,D0=L+c,D=D0+H=ab+z,g=E z=N0−r0D, 2g−D=e. The explicit inequalities of GlobalParityCrossUnitMismatch with target bound 4M give
    D>4M, g−H≥4M, D0−g≥4M, r0≥D−g+4M.
Actual ordinary core tangents at all needed own counts r0,r0+1 (indeed through r0+2) independent by the elementary last-coordinate proof since p_core≤c and p_core≤ab−L. The full true critical is
    r*=8M N0/D=R+4M e/D, R=4M(2r0+1),
so genuinely nonintegral with adjacent R,R+1 or R−1,R. For every word indicator x of population r0+x, exact G_w=g−D0x−Σ_neighbor x_neighbor; thus every chosen high really high with kernel≥4M, low really low with conormal≥4M, and any high kernel≤D−g. These signs hold even after exceptional change.

## 2. Guard-square parity patterns and row arithmetic

Let passive tuples f have standard integer parity. Each binary row fixed (guard k, passive f) has exactly one binary high label in the baseline:
* Switching guard rows k=00 and k=11 have OPPOSITE binary-high labels, flipped together when passive parity changes. In even fibers choose h_00=0,h_11=1, odd fibers choose h_00=1,h_11=0.
* Common guard row k=01 is fixed binary0 high, common row k=10 fixed binary1 high.

Within each passive plane, the true opposite-pattern edges of the guard square form two disjoint adjacent pairs, each consisting of ONE switching row and ONE common row: even pairs {00,10}, {11,01}; odd pairs {00,01}, {11,10}. Opposite pattern rows permit two opposite-direction real guard flows between high binary label of either row and low SAME label of the other row. This is key: the moving target is not a fictitious merged guard word.

Every binary row population R_row=2r0+1 at baseline. Its exact central gap sum is
    S_row=2N0−(D0+1)R_row−Σ_(neighbor rows) R_neighbor=e,
where neighbor rows differ in one ACTUAL guard or passive coordinate. This is exact own+incoming arm count, independent of the high binary choice. At baseline e+ lower R and e− upper R, pair each binary row internally saturating its correct high/low side. For e+ upper R+1 at root passive tuple f0=all zeros, upgrade row k00's original low binary1 owner to r0+1 (both high). For e− lower R−1 downgrade row00's original high binary0 (both low there). Then row00 of f0 has S_row=−e D0; its Hamming-neighbor rows have 0 gap (common guard rows01,10 at f0 and guard00 in passive neighboring tuples). All other rows have e, in particular root diagonal row11 retains gap e. Thus these are genuine mixed row/plane signs, noncovered by the trivial single-plane theorem.

At any nonroot passive plane f, in the pair anchored at switching row00 total gap=e b_(f,0) with b_(f,0)=1 if f neighbor of f0 and 2 otherwise, since its common partner retains gap e and its switch may be0 or e. In pair anchored at row11 total gap=e b_(f,3) with b_(f,3)=2 always. Summing over all nonroots, B0=2(M−1)−Hperp, B3=2(M−1). Notice the root needed residual chain extra1 and
    D0−(B0+B3+1)=D−4M>0.
This exact budget pays all inter-plane and root diagonal residuals.

## 3. TWO global cross channels, true common-high mover derivative

Take a reflected Hamiltonian path of the passive tuples starting f0 (consecutive tuples change ONE actual passive coordinate by ±1, hence parity flips). For e+ upper along the forward path send, separately for each switch row k=00 or11, the downstream sums of b_(f,k) (bounded by2(M−1)); reverse for e− lower. Source and target have the SAME active guard row k and binary label equal to source's parity-high at that switch; recipient has this label low because parity flips. At root e+ row00 both high use its ORIGINAL even label0, root e− recipient row00 both low; row11 switches normally. These unit source/target true capacities hold (cross obligations≤2(M−1)<4M). Every nonroot pair's net incoming-minus-outgoing equals b_(f,k) for upper, reverse for lower, so total remaining demand and supply in that pair balance.

For each cross unit on switching row k with binary label j choose its genuine moving owner at SAME passive source f and the COMMON HIGH guard neighbor C_j: row01 for j=0, row10 for j=1. Both common rows are adjacent by ONE actual guard coordinate to BOTH switching rows00 and11. Move only its actual passive path-edge coordinate. Terminal owner in recipient plane remains the SAME common-high active word, so projected own-core derivative zero; all inactive replacement-arm projected derivatives stay this common-high active word (or the motion-axis arm derivative0). Binary replacement at the common guard row is the constant common-low label, hence no central high relation there. Its two actual guard neighbor-arm directions reach the two switching rows. In an ordinary edge, those switches have OPPOSITE high labels at source, so for this mover's binary label j only one of them is high at source and low at recipient: the designated channel. At e+ root source row00 both high; for channel0 j=0 row11 at root low0, no spill; for channel3 j=1 row00 at recipient odd is high1, so extra derivative into that word has zero cokernel. At e− root recipient row00 both low; for channel0 j=1 source odd row11 low1, no spill; for channel3 j=0 source odd row00 low0, no spill. This explicitly checks the potentially dangerous second switching row for the exceptional edges. Thus EVERY global cross mover yields precisely its designated literal incoming coefficient functional times its pure radial in the actual selected target cokernel, no other projected spill. High source privacy not required.

Each cross mover is distance2 from its target (guard difference plus passive edge), actual labels can be selected distinct. Its source incoming arm is precisely its changed guard coordinate replacement. Cross counts at each high/low binary word ≤2(M−1), sufficient. Both channels can therefore be handled by the actual common-core rank-probe and cross derivative lemma jointly.

## 4. Remaining within-plane guard/binary flow including root diagonal

For a nonroot plane, after both cross channels each of its two opposite-pattern switch/common pairs has balanced remaining total supply and demand. Within each pair the common row still has row gap e (no cross assigned to common rows), so its switching row has residual gap −e. At upper e+ send ONE real guard-axis unit from the switching row's high binary label to its common partner's same-label low. At lower e− reverse, from the common high to its switching same-label low. This makes both row residuals zero; match remaining high-low inside each binary row by the literal binary-axis edge. All capacities fit since source/target gaps≥4M and cross plus one extra guard unit≤2M. Root requires a different local chain as follows.

e+ upper exceptional root: row00 both high supplies D0 total, root row11 gap+1 and sends B3 cross units, so its remaining low deficit is B3+1. Root common row01 has balanced its true row gap0 before any additional flow. Send B3+1 units from root row00 binary1 high to root row01 binary1 low (one physical guard edge), and B3+1 units from root row01 binary0 high to root row11 binary0 low (another guard edge). This is two separate actual high→low transfers, not a single distance2 fake movement. The common row01 receives and sends the same amount, root row11 deficit filled. Root row10 balanced internally. Root row00 also sends B0 cross units from its ORIGINAL binary0 high (not binary1). Its remaining surplus D0−B0−(B3+1)=D−4M>0 may be unused at upper. Match all balanced rows' remaining binary supplies/demands.

e− lower exceptional root: row00 both low, row11 original gap−1 plus B3 incoming cross units creates remaining high surplus B3+1. Reverse the same guard chain in the opposite binary labels: row11 binary1 high→row01 binary1 low, and row01 binary0 high→row00 binary0 low, amount B3+1 each. Root row00 cross receives B0 at its binary1 low (from odd predecessor), distinct from the chain's binary0 low. Its remaining total unfilled demand D0−B0−(B3+1)=D−4M>0 permissible. Row01,11 balanced, row10 balanced; match remaining binary rows. Note this is the same actual directed edge pattern as the upper root correction except first and second endpoints exchanged across the chain using available opposite labels, not fictitious reversal at a still-high word.

All cross/guard obligations per binarized word are at most 2(M−1)+[2(M−1)+1] <4M, by the explicit kernel/gap bound (often separate words). Therefore every role fits actual demand/supply; subsequent binary row matching uses all remaining required side. Baseline lower e+ and upper e− use direct binary row matching with no cross/guard obligations.

## 5. Common true probes, slots and two-Schur actual rank

Cross movers at source common guard words have at most 2(M−1) units per word: normal two switching channels have opposite binary labels, hence their common mover words distinct, and root upper sends original0 and row11 label1 likewise distinct. Within-active-plane flow (binary or guard step) chooses each source's mover word via fixed +1 cyclic shift on ONE chosen actual passive coordinate; map on source words injective, preserving both active coordinates. Each word receives at most one source's within outgoing count≤D−g. Cross+within load fits minimum r0≥D−g+4M, even at exceptional counts. All actual mover slots distinct and each at distance2 from its assigned target (motion direction vs off-source direction). The actual generic-core coefficient map onto ALL chosen outgoing arm coordinates and assigned target probe independence hold jointly, by the proved local pure-core rank-open theorem. No duplicate copies needed.

The exact cross derivative B_C is the injective cross-probe map times surjective cross-coefficient map (§3), so rank=#cross units, true residual kernel annihilates cross coefficients, residual quotient divides by cross probe span. Both split by words and inactive passive planes. Since ALL probes and coefficient coordinates were jointly independent, the remaining within coordinates/probes are still independent on this true kernel/quotient, on the SAME actual core tuple. Within moves along the actual active binary or guard axis preserve passive-plane blocks; use PrivacyFreeActivePlane polynomial specialization per block and common amplitude nonvanishing on the true residual spaces, then the two Schur steps of GlobalParityCrossUnitMismatch: B_C+η B_I achieves cross+within projected derivative rank on central K,Q, actual owner curves with amplitudes (1,ηλ) have that derivative, outer central pivot Schur gives actual full rank. Thus upper spans and lower independent at the exact ordinary adjacent counts, and ALL ranks by adding/deleting actual tangent blocks.

## 6. Exactly THREE appended binary factors: one guard, one passive, special two-plane pattern

For completeness the previous square-guard method needs ≥4 appended factors. If there are exactly three appended factors all binary, use main binary, ONE binary guard p=2, ONE binary passive q=2. Same d=2,t=1 elementary Bezout core with H=3 and total binary rows4, choose w≥H+4+2. Exact true critical R=4(2r0+1) plus 4e/D (D>4), all actual high/low capacities≥4, r0≥D−g+4. Baseline row0 switching high label by passive parity: root f0=0 high0, other f1=1 high1. Common guard row1 fixed high0 across both planes. Then in the unique NONROOT plane row0 and row1 are opposite-pattern, sufficient for ONE actual guard flow. Root row0 exceptional upgrade/downgrade as before:
* e+ upper: root row0 both highs gap−D0; root row1 and f1 row0 gaps0; f1 row1 gap+1. Send one actual cross unit root row0 high0→f1 row0 low0. Common off-guard mover at root row1 high0 has terminal common high in f1, only designated projected cross term. Then f1 row0 high1→f1 row1 low1 one guard step. Both recipient rows balanced; root row1 balanced; root row0 extra high surplus unused.
* e− lower: root row0 both lows gap D0; root row1 and f1 row0 gaps0; f1 row1 gap−1. Send one guard step f1 row1 high0→f1 row0 low0, then cross f1 row0 high1→root row0 low1. Cross mover at f1 common row1 binary1 is common LOW; its own core and inactive-arm words all common low, true zero kernel, and only designated guard-arm derivative from high yields low target. Thus no spill even though terminal is low. Root row0 remains unused positive low capacity; other rows balanced.
Baselines same-sign row matching. Use fixed binary passive shift for all within active flows; cross and within slot total ≤D−g+4≤r0. All selected probe and coefficients jointly independent; same two-Schur argument closes both true adjacent ranks. Thus exactly three all-binary appended factors covered. Exactly two appended factors use earlier UnitMismatchBezoutLine (d=q=2).

Combined with prior results, for ANY given list of at least two appended dimensions ≥2 and any chosen main d among them with reduced 1≤t<d, these explicit elementary skew cores give BOTH signed unit-mismatch nonperfect all-rank families: main d≥3 use GlobalParityCrossUnitMismatch; d=2 with one other factor use BezoutLine; with a nonbinary guard and ≥1 passive use BinaryGuardUnitMismatch; remaining all-binary lists use this addendum. No appended dimension is changed. This is strongest yet about arbitrary appended lists and prescribed rational density t/d, but TRUE CORE is tailored and e=±1; not unrestricted arbitrary full preassigned formats, low-aspect rectangular core, or general mismatch.

## 7. Replay scope

Exact row/sign/root arithmetic, two-channel actual parity edges, common-high derivative spill checks (including root exception), root guard chain and within-pair flows, distinct mover population bounds, both criticals for square guard over heterogeneous passive lists; separate three-binary guard endpoint literal checks. No prior tensor ranks or old computations rerun.

```python
#!/usr/bin/env python3
"""Square-guard dual channels and exactly-three-binary endpoint arithmetic."""
from fractions import Fraction
from itertools import product
from collections import Counter
from math import prod
def path_for(qs):
    path=[()]
    for q in qs:path=[f+(i,) for i in range(q) for f in (path if i%2==0 else path[::-1])]
    return path
def change(f,h,a):return f[:h]+(a,)+f[h+1:]
def hd(f,g):return sum(a!=b for a,b in zip(f,g))
def neighbors(f,qs):return [change(f,h,a) for h,q in enumerate(qs) for a in range(q) if a!=f[h]]
cases=crosses=guards=0
for qs in [(2,),(2,2),(2,2,2),(3,2),(2,3,2)]:
    path=path_for(qs);M=len(path);Hp=sum(q-1 for q in qs);H=3+Hp;root=path[0]
    assert all(hd(f,g)==1 and (sum(f)-sum(g))%2 for f,g in zip(path,path[1:]))
    w=H+4*M+2
    for e in [-1,1]:
        a=1+2*w;z=w;b=2*z*(a+H-2)-z-e;L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
        D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
        assert 2*g-D==e and D>4*M and g-H>=4*M and D0-g>=4*M and r0>=D-g+4*M
        R=4*M*(2*r0+1);star=Fraction(8*M*N0,D)
        assert star==R+Fraction(4*M*e,D)
        for lower in [False,True]:
            high={(f,k):{sum(f)%2 if k==0 else 1-sum(f)%2 if k==3 else int(k==2)} for f in path for k in range(4)}
            exc=(e>0 and not lower) or (e<0 and lower)
            if exc:high[root,0]={0,1} if e>0 else set()
            pop={(f,k,j):r0+int(j in high[f,k]) for f in path for k in range(4) for j in range(2)}
            gaps={}
            for f in path:
                for k in range(4):
                    for j in range(2):
                        incoming=pop[f,k,1-j]+sum(pop[f,h,j] for h in [k^1,k^2])+sum(pop[ff,k,j] for ff in neighbors(f,qs))
                        G=N0-D0*pop[f,k,j]-incoming;gaps[f,k,j]=G
                        assert G<=-4*M if j in high[f,k] else G>=4*M
            supply={u:max(-G,0) for u,G in gaps.items()};demand={u:max(G,0) for u,G in gaps.items()};load=Counter()
            assert sum(pop.values())==R+(e if exc else 0)
            assert (sum(pop.values())<star if lower else sum(pop.values())>star)
            def within(f,k,j,h,i,n):
                assert (k==h and j!=i) or (j==i and (k^h) in [1,2])
                supply[f,k,j]-=n;demand[f,h,i]-=n
                shift=change(f,0,(f[0]+1)%qs[0]);load[shift,k,j]+=n
                assert min(supply[f,k,j],demand[f,h,i])>=0
            if exc:
                B={}
                for k in [0,3]:
                    ds=[0]+[1 if k==0 and hd(f,root)==1 else 2 for f in path[1:]]
                    B[k]=sum(ds)
                    for i in range(M-1):
                        n=sum(ds[i+1:])
                        if not n:continue
                        f,ff=(path[i],path[i+1]) if e>0 else (path[i+1],path[i])
                        j=sum(f)%2 if k==0 else 1-sum(f)%2
                        common=j+1
                        assert j in high[f,k] and j not in high[ff,k]
                        assert j in high[f,common] and j in high[ff,common]
                        # Both switching rows adjacent to common; exactly one high->low destination.
                        assert [h for h in [common^1,common^2] if j in high[f,h] and j not in high[ff,h]]==[k]
                        supply[f,k,j]-=n;demand[ff,k,j]-=n;load[f,common,j]+=n
                        assert min(supply[f,k,j],demand[ff,k,j])>=0
                        crosses+=1
                for f in path[1:]:
                    for k in [0,3]:
                        j=next(iter(high[f,k]))
                        h=next(h for h in [k^1,k^2] if j not in high[f,h])
                        if e>0:within(f,k,j,h,j,1)
                        else:within(f,h,1-j,k,1-j,1)
                        guards+=1
                n=B[3]+1
                if e>0:
                    within(root,0,1,1,1,n);within(root,1,0,3,0,n)
                else:
                    within(root,3,1,1,1,n);within(root,1,0,0,0,n)
                guards+=2
            for f in path:
                for k in range(4):
                    for j in range(2):
                        n=min(supply[f,k,j],demand[f,k,1-j])
                        if n:within(f,k,j,k,1-j,n)
            assert (sum(supply.values())==0 if lower else sum(demand.values())==0)
            assert all(n<=pop[u] for u,n in load.items())
            cases+=1
print(f"PASS: {cases} square-guard profiles, {crosses} true dual-channel edges, {guards} root/local guard flows")
# Exactly three appended binary factors (2 guard rows, 2 passive labels).
three=0;H=3;w=H+4+2
for e in [-1,1]:
    a=1+2*w;z=w;b=2*z*(a+H-2)-z-e;L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
    D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
    R=4*(2*r0+1);assert Fraction(8*N0,D)==R+Fraction(4*e,D)
    for lower in [False,True]:
        high={(0,0):{0},(1,0):{1},(0,1):{0},(1,1):{0}}
        exc=(e>0 and not lower) or (e<0 and lower)
        if exc:high[0,0]={0,1} if e>0 else set()
        pop={(f,k,j):r0+int(j in high[f,k]) for f,k,j in product(range(2),repeat=3)}
        gaps={(f,k,j):N0-D0*pop[f,k,j]-(pop[1-f,k,j]+pop[f,1-k,j]+pop[f,k,1-j]) for f,k,j in pop}
        supply={u:max(-G,0) for u,G in gaps.items()};demand={u:max(G,0) for u,G in gaps.items()};load=Counter()
        def send(a,b,mover,n=1):
            assert hd(a,b)==1 and hd(a,mover)==1 and hd(b,mover)==2
            supply[a]-=n;demand[b]-=n;load[mover]+=n
            assert min(supply[a],demand[b])>=0
        if exc:
            if e>0:
                send((0,0,0),(1,0,0),(0,1,0))
                send((1,0,1),(1,1,1),(0,0,1))
            else:
                send((1,1,0),(1,0,0),(0,1,0))
                send((1,0,1),(0,0,1),(1,1,1))
        for f,k,j in pop:
            n=min(supply[f,k,j],demand[f,k,1-j])
            if n:send((f,k,j),(f,k,1-j),(1-f,k,j),n)
        assert (sum(supply.values())==0 if lower else sum(demand.values())==0)
        assert all(n<=pop[u] for u,n in load.items())
        three+=1
print(f"PASS: {three} exactly-three-binary endpoint profiles, actual literal cross/guard/within flow")
```

```
08ce4fa4b0f564befb8c6c8c17e3f679efe1e6e707e0861f866b52d62a33fa07  -
PASS: 20 square-guard profiles, 108 true dual-channel edges, 128 root/local guard flows
PASS: 4 exactly-three-binary endpoint profiles, actual literal cross/guard/within flow
```
