# Arbitrary appended lists and signed divisible mismatch at any specified active density

PAPER addendum combining GlobalParityCrossUnitMismatch, BinaryGuardUnitMismatch, AllBinarySquareGuardUnitMismatch and the exact common-core two-Schur method. Removes the earlier reduced t/d restriction and the signed unit-mismatch restriction. For EVERY preassigned appended list of at least two actual dimensions ≥2, every chosen physical main width d in that list, every integer 1≤t<d, and every nonzero signed integer e divisible by gcd(d,t), construct an explicit elementary three-core with exact density equation d g−tD=e, and prove BOTH adjacent NONPERFECT ordinary ranks. The global fractional offset remains small (|N e|/D<1) in this construction. This is not arbitrary preassigned full-format AOP/Lean closure or arbitrary large global mismatch; the tailored core and explicit gates remain mandatory.

## 1. General Bezout core and quantitative true sign/slot bounds

Let d≥2 be any chosen appended physical factor. All remaining actual factors (nonempty) have total product N, degree Hrest=Σ(q_i−1); H=d−1+Hrest. Fix 1≤t<d, put h=gcd(d,t), \hat d=d/h,\hat t=t/h (coprime, \hat d≥2). Let e=h e0 be any nonzero signed integer multiple of h, and ε=|e|≥1. Choose a_0∈{1,...,\hat d−1} with \hat t a_0≡1 mod \hat d, z_0=(\hat t a_0−1)/\hat d ≥0. Any integer
    w ≥ H+Nε+|e0|+2
is sufficient. Define
    a=a_0+\hat d w, z=z_0+\hat t w,
    b=\hat d z(a+H−2)−\hat t z−e0,
    L=a+b−2, E=L+H, r0=ab−E, c=r0+z.
Then \hat d z−\hat t a=−1, and exact N0=abc,D0=L+c,D=D0+H=ab+z,g=E z=N0−r0D. In particular
    d g−tD=h[\hat d z E−\hat t(ab+z)]
             =h[−b+\hat d z(a+H−2)−\hat t z]=h e0=e.
Thus full actual critical is r*=Nd N0/D=R+N e/D, R=N(d r0+t).

Verify simultaneous quantitative bounds: a≥\hat d w, z≥w, H≥2 and |e0|≤w−2 give
    b≥w[\hat d² w−(\hat d−1)]−|e0|≥\hat d w²>0
since (\hat d−1)w(\hat d w−1)≥w. E≥a+b, g=E z≥w, D≥ab≥\hat d² w³. Using the exact density equation and \hat d−\hat t≥1,
    g−H≥Nε,
    D0−g=(d−t)D/d−H−e/d≥D/\hat d−H−|e0|≥w−H−|e0|≥Nε+2,
    r0−(D−g)=(z−1)E−z≥z−2≥w−2≥Nε,
    D>Nε.
Hence r0>0 and Nε/D∈(0,1), with exactly R,R+1 true adjacent ranks for positive e or R−1,R for negative. All ordinary core counts through r0+2 satisfy p_core≤c and p_core≤ab−L since z≥2,H≥2. The previous elementary last-coordinate core proof therefore gives genuine independent full core tangents at the actual owner counts r0 and r0+1 (indeed up to r0+2). No CP0284 or larger core classification. Every high-count word in every allocation below genuinely has kernel dimension≥Nε, every low-count word truly has conormal≥Nε, by G_word=g−D0 x_word−Σ_neighbor x_other with x∈{0,1}. Each high kernel is at most D−g. These bounds ensure all forthcoming actual slots and flows even for large fixed ε.

## 2. d≥3, arbitrary passive list: sign and parity flow scaling

This is exactly the actual parity-switch construction of GlobalParityCrossUnitMismatch, now with scaled signed imbalance. Baseline each d-line has t high labels (one switching label via parity) and d−t low labels, with common mover label high or low (d≥3 guarantees one). At lower R for e>0, upper R for e<0, every fiber total gap e has the same sign, so privacy-free direct line flow saturates proper side. At exceptional opposite rank change ONE root switching label (upgrade for e>0, downgrade for e<0), so root plane gap is e−sign(e)·Aline, Aline=D0+d−1, neighboring plane gaps sign(e)(ε−1), and nonneighbors e. Root opposite surplus/capacity Aline−ε>0. The nonroot units requiring cross balance are ε−1 at each neighbor and ε otherwise, nonnegative integers. Their total
    Btot=(N−1)ε−Hrest,
and Aline−ε−Btot=D−Nε>0. Route them along the same actual reflected Hamiltonian path from root/into root by the same suffix sums, now edge amounts ≤(N−1)ε. Every actual source/target selected switching word has true capacity≥Nε, so cross allocation fits. Remaining fiber totals balanced except root with correct unused global excess, and actual complete active-line flows saturate all remaining required side.

All common-high or common-low cross derivative arguments of GlobalParityCrossUnitMismatch depend ONLY on label status and parity flips, unchanged (including exceptional root). Every cross mover word needs ≤Nε slots; within movers via fixed inactive shift at most D−g slots and shift injective. The new r0≥D−g+Nε bound covers their actual combined loads. The simultaneous genuine coefficient/radial probes and cross K_C/Q_C residual + within plane common nonzero block minors + η Schur + actual t Schur argument are identical. Therefore both true adjacent ordinary ranks hold, for ANY t (including nonreduced and t=d−1) and either e sign divisible by h.

## 3. d=2 with exactly one remaining factor: arbitrary width, no common label required

Here t=1,h=1. Write remaining width q=N≥2. Use the parity line pattern (active high label = parity of the single inactive coordinate), path of inactive labels 0,...,q−1, same baseline and root ±1 owner exception. All line gap and path balance arithmetic in §2 applies, with Hrest=q−1 (complete inactive graph); cross units =ε−1 per nonroot, root surplus Aline−ε sufficient. For a directed cross edge source switching high binary label j to recipient same-label low, choose mover at source fiber's OPPOSITE binary label 1−j (off-motion axis). At an ordinary edge the mover source own word is low and terminal opposite label high; at e+ exceptional root source both labels high, mover terminal high; at e− exceptional root recipient both labels low, mover source low. Therefore mover's own-core derivative either has no central kernel coefficient (source low) or projects to zero (terminal high). The ONLY inactive replacement axis is the actual moving axis, derivative0. Its binary replacement is precisely its designated incoming source arm; no other arm/spill exists. Thus every cross derivative is exact rank-one despite no common label. All cross movers genuine source off-motion neighbors, target distant by two coordinates. Same within active-line shift slots and cross+within rank composition as above. This proves arbitrary signed e for all d=2 two-appended-factor lists; e=±1 is previous direct no-cross special case.

## 4. Binary main with nonbinary guard p≥3 and arbitrary remaining passive list

If d=2 and at least one nonbinary guard p≥3 exists among remaining factors, choose it as guard provided there is a further nonempty passive list; if not §3 covers. Let M be product of further list, N=pM, Hpass passive degree. Use exactly the true binary row statuses, guard common highs and passive parity pattern of BinaryGuardUnitMismatch. Each baseline binary row gap=e. At root exceptional switching guard0 row changes owner by sign(e): its gap e−sign(e)(D0+1), common rows of root and guard0 rows of passive neighbors gap sign(e)(ε−1), all other rows e. Hence nonroot plane magnitude pε−1 if passive-neighbor, pε otherwise. Sum B=p(M−1)ε−Hpass. Root row0 opposite surplus/capacity D0+1−ε.

Cross Hamilton flows on guard0 using common-high guard1/guard2 movers now send downstream sums of these nonnegative plane magnitudes ≤p(M−1)ε. Actual projected cross derivative proof is unchanged with exact sign statuses, all cross edges still single passive-axis parity flips. Nonroot planes' remaining common row gaps e, switching row0 opposite aggregate −(p−1)e. Transfer ε units between row0 and each common row on opposite-pattern one-/two-edge guard paths, reversing for negative, then binary row match; same actual high↔low labels. Each physical word's cross+guard outgoing/incoming count ≤p(M−1)ε+(p−1)ε<Nε. At root exceptional plane, common rows now have gap sign(e)(ε−1) instead of zero: for e>0 send ε−1 direct guard units from each appropriate matching binary high of the BOTH-HIGH root row0 to each common row low; for e<0 reverse via common high to BOTH-LOW root row0. These are actual guard one-step edges, each common row's remaining binary pair balanced. Total opposite root demand/supply used equals
    B+(p−1)(ε−1),
and root remaining surplus/capacity is
    D0+1−ε−B−(p−1)(ε−1)=D−pMε>0.
All individual cross+guard reservations fit ≥Nε true gaps/kernel (root total bound also ≤Nε). Other row matches, within-active-plane slot injection, actual joint probe ranks and two-Schur composition exactly the prior BinaryGuardUnitMismatch steps. Thus arbitrary signed e in this case.

## 5. Binary main with square guard (two true binary factors) and passive list

When d=2 and all remaining appended dims binary with ≥3 remaining axes, use the two binary guards 00,01,10,11 and remaining nonempty passive product M. Write N=4M and Hpass passive degree. Use precisely the ALL-BINARY square-guard patterns and TWO SWITCH channels of AllBinarySquareGuardUnitMismatch. At root exception row00 gap e−sign(e)(D0+1); common root rows01,10 and row00 in passive neighbor fibers gaps sign(e)(ε−1); all other rows e, including root row11. For nonroot planes magnitude in switch00's two-row component =2ε−1 at neighbor and 2ε otherwise; switch11 component always 2ε. Therefore cross Hamilton channel sums
    B0=2ε(M−1)−Hpass, B3=2ε(M−1)
for the two switches, edge units ≤2ε(M−1). Their real common-high moving-arm parity proof is unchanged, including the exceptional root. Each nonroot component's common row residual e is balanced by ε guard units from/into its switching row before binary row match, via the same literal guard edge.

Root extra diagonal residual: at positive upper, row11 gap ε plus its outgoing cross B3 leaves deficit B3+ε. Common row01 gap ε−1. Thus send B3+2ε−1 from root row00 binary1 high to row01 binary1 low, then B3+ε from row01 binary0 high to row11 binary0 low. These are the same two real guard edges of the unit proof, with scaled counts. Balance row10's ε−1 gap by direct row00 binary0 high→row10 binary0 low ε−1; root channel00 uses its own original binary0 high for B0 cross units. At negative lower reverse that guard chain in complementary true high/low labels (row11 high1→row01 low1, then row01 high0→root row00 low0), with respective amounts B3+ε and B3+2ε−1, and row10 high1→root row00 low1 by ε−1. Cross receives B0 at root binary1 low. All subsidiary rows now balanced. Root total unused surplus/capacity is exactly
    D0+1−ε−(B0+B3+3ε−2)=D−4Mε>0.
Each root word's cross plus guard reservations ≤4Mε (each channel ≤2(M−1)ε and each guard chain segment ≤2Mε). Nonroot units smaller. Total within+cross mover load per physical word ≤D−g+Nε as before. The same exact joint core probes and two-Schur proof applies; no new geometrical claim about grouping the two binary guard factors.

If exactly three appended factors all binary (main binary, one binary guard, one binary passive), use the special endpoint pattern of AllBinarySquareGuardUnitMismatch. Here N=4. The only nonroot plane's two binary rows have total magnitude (ε−1)+ε=2ε−1. Cross send that amount root row0↔other row0 as appropriate, using actual common high/low guard1 mover as previously. Then guard-flow ε units between other plane's opposite-pattern row0 and row1 with sign direction (upper row0 high→row1 low, lower reverse); both rows balanced. Root common row1 has ε−1 gap magnitude: send ε−1 actual direct guard units from matching binary root row0 high to common low for upper, reverse via common high into root row0 low for lower. These are feasible because root row0 BOTH high or BOTH low. Root opposite unused capacity/supply is D0+1−ε−(2ε−1+ε−1)=D−4ε>0. All obligations ≤4ε=Nε, exact shifts/derivative/cross residual two-Schur unchanged. Two total appended binary factors fall under §3.

## 6. Exact conclusion and remaining scope

For EVERY fixed appended dimension list of at least two factors, choose any main physical d; all cases above cover all possibilities. For ANY integer 1≤t<d, including gcd(d,t)>1, and ANY nonzero signed e divisible by that gcd (which is necessary for the integer equation d g−tD=e), the explicit elementary core families of §1 give BOTH true nonperfect adjacent ordinary criticals R,R+1 or R−1,R, and all ordinary ranks by deletion/addition. The actual core fractional gap is g/D=t/d+e/(dD), tending to the desired fraction from its signed side. No primality, equal sizes, common-dimensional divisibility or active high-density restriction on the appended list. Arbitrary preassigned FULL formats still not proved; the core is tailored, the overall rank offset absolute <1, and actual general-density many-plane cases outside these explicit imbalance patterns remain.

## 7. Replay

New exact nonreduced-density Bezout identities with signed divisible mismatch, all quantitative owner/core/critical gates, and ring/guard/square scaled exceptional flux counts. It does not rerun old tensor witnesses or the earlier actual derivative calculations, which are unchanged and separately proved.

```python
#!/usr/bin/env python3
"""Signed nonunit mismatch, nonreduced-density core and scaled path budgets."""
from math import gcd,prod
from fractions import Fraction
cases=0
for d in range(2,26):
    for t in range(1,d):
        h=gcd(d,t);dd=d//h;tt=t//h;a0=pow(tt,-1,dd);z0=(tt*a0-1)//dd
        for qs in [(2,),(5,),(2,3),(2,2),(2,2,2),(3,2,5)]:
            N=prod(qs);Hr=sum(q-1 for q in qs);H=d-1+Hr
            for e0 in [-11,-2,-1,1,2,11]:
                e=h*e0;eps=abs(e);w=H+N*eps+abs(e0)+2
                a=a0+dd*w;z=z0+tt*w;b=dd*z*(a+H-2)-tt*z-e0
                L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
                D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
                assert dd*z-tt*a==-1 and d*g-t*D==e
                assert r0+2<=min(c,a*b-L) and r0>0
                assert D>N*eps and g-H>=N*eps and D0-g>=N*eps and r0>=D-g+N*eps
                R=N*(d*r0+t);star=Fraction(N*d*N0,D)
                assert star==R+Fraction(N*e,D) and star.denominator>1
                if d>=3 or len(qs)==1:
                    Aline=D0+d-1;B=(N-1)*eps-Hr
                    assert 0<=B<=N*eps and Aline-eps-B==D-N*eps>0
                elif any(q>=3 for q in qs):
                    p=next(q for q in qs if q>=3);passive=list(qs);passive.remove(p)
                    M=prod(passive);Hp=sum(q-1 for q in passive);B=p*(M-1)*eps-Hp
                    assert 0<=B<=N*eps and B+(p-1)*(eps-1)<=N*eps
                    assert D0+1-eps-B-(p-1)*(eps-1)==D-N*eps>0
                elif len(qs)==2:
                    assert N==4
                    B=2*eps-1
                    assert B+eps-1<=N*eps and D0+1-eps-B-(eps-1)==D-N*eps>0
                else:
                    M=N//4;Hp=len(qs)-2
                    B0=2*eps*(M-1)-Hp;B3=2*eps*(M-1)
                    assert min(B0,B3)>=0 and B3+2*eps-1<=N*eps
                    assert D0+1-eps-(B0+B3+3*eps-2)==D-N*eps>0
                cases+=1
print(f"PASS: {cases} signed nonreduced-density profiles, exact core/critical and all append-pattern scaled budgets")
```

```
84769516a0050391b8ccb6f7d4bc7aea5c94a7f346d9cf50bfb9a034bc7cd119  -
PASS: 10800 signed nonreduced-density profiles, exact core/critical and all append-pattern scaled budgets
```
