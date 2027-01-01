# Both actual mixed-sign criticals of one five-factor format

PAPER arithmetic application of CrossWordActualTransfer (true incoming relation probes, distant evaluation probes, designated-axis fiber movement), preserving its local CP0773/CP0783 gates and proofs. It is a specified two-critical example, not a universal format theorem. No Lean.

Take actual format (A,B,C,E_1,E_2)=(10,38,331,3,4), coordinate Hamming grid 3×4. Ambient vector dimension N=1,509,360, affine tangent dimension D=382. The critical quotient is 754680/191, strictly between 3951 and 3952. In both certificates word owner counts are 329 or330.

For r_w=329 the actual CP0773 AB parameters are:
    v=13,d=5,B0=25,q=51,n=10,δ=1,U=5,V=5,w0=0,k=4,t=1,e=1,J=11.
The local gates hold: J11≤Ud25, B0−J14>d5 and 2n+1=21≤25, V5≥δk+e=5, v−kt9≥5,d≤v−δ12,v≥2δ. For r_w=330:
    v=12,d=4,B0=26,q=50,n=12,δ=2,U=6,V=6,w0=2,k=2,t=1,e=0,J=13.
Gates J13≤Ud24, B0−J13>d4 and 2n+1=25≤26, V6≥δk+e=4, v−kt10≥4,d≤10,v≥4. These are the exact retained local physical gates, not per-format rank scans.

## Lower critical r=3951
Assign r_w=330 at the three high words (0,0),(1,0),(2,0), and r_w=329 at all nine other words. Mark count 3·330+9·329=3951. Hamming incoming radials in each high word: two other high neighbors along the 3-axis and three low neighbors along the 4-axis, I=2·330+3·329=1647. In each low word: two other lows along 3-axis, one high and two lows along 4-axis, I=4·329+330=1646.

High choice of perfect packets b_w=27 with q=50 yields R_w=1647−27·50=297, h_w=330−331+27=26, s_w=330−26·12=18, true mixed interval. Core surplus kernel 18·2=36; core deficit(26−18)·2=16 plus R297 neighbors. Hence G_w=36−16−297=−277, actual tangent kernel dimension277. Low b_w=32 with q51 gives R=1646−32·51=14, h_w=329−331+32=30, s_w=329−30·10=29, true mixed. Low core surplus29·4=116, core deficit1 plus14 neighbors; G_w=101 actual conormal dim101. These signs agree with direct ambient counts.

Designated physical axis E_2 (dimension4). Each of the three fibers (fixed E_1 index) contains exactly one high and three lows. The chosen high has 660 incoming actual OWNERS from the two off-axis high neighbors, enough for 277 distinct movers; its isolated-neighbor R_w=297≥277. Route its kernel277 to the three low words in same fiber, for example 101+101+75. The chosen movers are distant to their actual assigned low target. Thus each fiber transfers all277 kernel dimensions by the exact CP0783/cross-word probe and single-axis rate theorem. Global K=831, C0=909, repair minimum831, giving true full independent lower rank. N−3951·D=78 equals remaining global conormal dimension, as required.

## Upper critical r=3952
Use instead the four high words (0,j), j=0,1,2,3 (entire first E_1 row) with r_w=330, and r_w=329 at all eight other words. Mark count 4·330+8·329=3952. High I=3·330+2·329=1648. Low I=330+4·329=1646, unchanged from the previous certificate's low.

High b_w=27 gives R=1648−27·50=298, h=26,s=18 as before, so G_w=36−16−298=−278. Low unchanged yields G_w=101. Designate now E_1, the actual physical 3-axis (not E_2): each of the four fibers has one high and two lows. High off-axis incoming owners from its three other high row words total3·330=990 (many distinct true movers), and R298≥202. Route101 to each of its two lows. Thus each designated fiber transfers202 independent directions through true actual motions of this one physical axis. Global K=1112, C0=808; transfer808 fills every low cokernel, giving true full span at upper rank3952. Actual formal excess3952·D−N=304=1112−808.

Each rank has its own legitimate actual configuration, common Gale G, and one designated physical factor motion within that configuration; there is no requirement to use the same chosen marks or same designated axis across two separately proved critical ranks. The full cross-word proof supplies simultaneous rank-open intersection per configuration, not a numerical inference from integer gates. Deleting true full tangent blocks from the lower witness and adding actual marks to the upper witness gives expected rank at EVERY ordinary rank for this exact genuinely nonperfect five-factor format.

## Explicit distinct mover labels and finite common-open condition
Label every owner by (physical word, integer owner slot 1..r_w). At floor, for high word (i,0) choose the first 277 owners of the high word ((i+1) mod3,0). Assign labels1..101 to destination (i,1), labels102..202 to (i,2), labels203..277 to (i,3) (75 labels). Each mover differs from source in the off-axis E_1 only and is distant from its assigned low target. Distinct mover labels within and across the three fibers hold because their originating high words are a permutation of the three high words. They all fit their genuine r_w=330 populations and source R297. At ceil, for high (0,j) choose first202 owners of high (0,(j+1) mod4); assign labels1..101 to (1,j), labels102..202 to (2,j). Again globally distinct actual label choices, available populations330 and R298; off-axis E_2 relation and low distance two exact. For each rank the same actual AB/G nonempty-open intersection of the theorem simultaneously requires independent high incoming coefficient probes for THESE chosen labels and independent low distant evaluation probes for THESE labels. These are genuine actual label choices; no freely rotated kernel planes, separately synthesized evaluations, or cross-axis plane substitutions. One designated axis motion per rank; private rate rank-opens for all its fibers meet. Thus the explicit flow realizes exactly the transfer counts above.


## Exact discrete gate/label replay
Python 3 exit 0, exact arithmetic and actual distinct mover slots for both certificates. Script SHA256 c1cef9d70a411acc644022526c424257de556ce2bac9fadcd0973b653d57ae0c. This verifies the case arithmetic/owner allocation, not an ambient tensor computation; actual open/rank theorem used above.

```python
#!/usr/bin/env python3
"""Exact two-critical arithmetic and actual mover label checks."""
from itertools import product
from fractions import Fraction
A,B,C=10,38,331;ex=(3,4)
W=list(product(range(3),range(4)));P=len(W);H=sum(x-1 for x in ex)
N=P*A*B*C;D=A+B+C+H-2;star=Fraction(N,D)
def axis(u,v):
    diff=[i for i in range(len(u)) if u[i]!=v[i]]
    return diff[0] if len(diff)==1 else None
def gates(r):
    v=(A-1)*B-r;d=v-A+2;B0=B-v;q=B+v;n,delta=divmod(q,d)
    U,w=divmod(B0,d);V=n-U;k=d-delta;t=(delta+1)//2;e=delta%2;J=2*V+1
    assert 0<v<B and d>0 and n>=2 and 0<delta<d
    assert V>=1 and J<=U*d and B0-J>d and (2*n+1<=B0 or (A>=5 and B0-J>=U))
    assert V>=delta*k+e and v-k*t>=d and d<=v-delta and v>=2*delta
    return q,n,delta,k
for r in [3951,3952]:
    lower=(r==3951);assert r==(int(star) if lower else int(star)+1)
    ax=1 if lower else 0
    rv={u:329+int(u[ax]==0) for u in W};assert sum(rv.values())==r
    stats={}
    for u,x in rv.items():
        q,n,de,k=gates(x)
        I=sum(rv[v] for v in W if axis(u,v) is not None)
        pack=27 if u[ax]==0 else 32
        R=I-pack*q;hc=x-C+pack;s=x-hc*n
        g=A*B*C-x*(A+B+C-2)-I
        assert R>=0 and hc>=2 and 0<s<hc
        assert s*k-(hc-s)*de-R==g
        stats[u]=(g,R)
    K=sum(max(0,-g) for g,R in stats.values())
    L=sum(max(0,g) for g,R in stats.values())
    assert L-K==N-r*D
    chosen=set();from_={u:0 for u in W};to={u:0 for u in W}
    for u in W:
        if u[ax]!=0:continue
        off=1-ax
        owner=list(u);owner[off]=(owner[off]+1)%ex[off];owner=tuple(owner)
        assert axis(u,owner)==off
        m=0
        for t in range(1,ex[ax]):
            target=list(u);target[ax]=t;target=tuple(target)
            assert axis(u,target)==ax and axis(owner,target) is None and owner!=target
            amount=([101,101,75][t-1] if lower else 101)
            for slot in range(m+1,m+amount+1):
                assert slot<=rv[owner] and (owner,slot) not in chosen
                chosen.add((owner,slot))
            from_[u]+=amount;to[target]+=amount;m+=amount
    assert sum(from_.values())==sum(to.values())==min(K,L)
    for u,(g,R) in stats.items():
        assert from_[u]<=min(max(0,-g),R)
        assert to[u]<=max(0,g)
    print("PASS",("floor" if lower else "ceil"),r,"axis",ax+1,"K",K,"C",L,"distinct movers",len(chosen))
print("critical",star,"ambient",N,"affine dimension",D)
```

```
c1cef9d70a411acc644022526c424257de556ce2bac9fadcd0973b653d57ae0c  -
PASS floor 3951 axis 2 K 831 C 909 distinct movers 831
PASS ceil 3952 axis 1 K 1112 C 808 distinct movers 808
critical 754680/191 ambient 1509360 affine dimension 382
```
