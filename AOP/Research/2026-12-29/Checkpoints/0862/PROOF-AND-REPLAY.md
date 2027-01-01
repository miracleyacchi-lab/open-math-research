# Binary active density with a guard factor, arbitrary mixed appended list

PAPER addendum to GlobalParityCrossUnitMismatch, addressing its d=2 exception when there exists a second true appended factor of size p≥3. Use an ACTUAL active plane of the binary and guard factors; remaining inactive list arbitrary nonempty. Two physical common-high guard words enable exact global cross derivatives, and row residuals are transferred within active planes on real guard edges. Both signed nonperfect adjacent criticals of an explicit elementary three-core are proved. All-binary appended list with >1 inactive factor is NOT covered. No Lean/H3 or arbitrary format closure.

## 1. Exact dimensions and true rank counts

Take actual appended factors of sizes 2, p≥3, and ANY nonempty additional list q_i≥2. Their product M=∏q_i, inactive degree Hperp=Σ(q_i−1), H=p+Hperp (since binary contributes1 and guard p−1). Fix e=±1 and any integer w≥H+pM+2. Use the UnitMismatchBezoutLine elementary core for d=2,t=1:
    a=1+2w, z=w, b=2 z(a+H−2)−z−e,
    L=a+b−2, E=L+H, r0=ab−E, c=r0+z.
Then 2z−a=−1 and exactly
    N0=abc, D0=L+c, D=D0+H=ab+z,
    g=N0−r0D=E z, 2g−D=e.
As in GlobalParityCrossUnitMismatch (its size inequalities with target count bound pM in place of M), we have
    D>pM, g−H≥pM, D0−g≥pM, r0≥D−g+pM>0;
indeed b≥2w², a≥2w,E≥a+b,z=w, D≥ab, and r0−(D−g)=(z−1)E−z≥z−2≥pM. Actual core counts through r0+2 satisfy p_core≤c and p_core≤ab−L because z≥2,H≥2, so genuine ordinary core tangent independence at them follows from the elementary last-coordinate core proof. No CP0284 upper/lower theorem or AOP classification.

The exact actual full product critical is
    r*=2pM N0/D = R+pM e/D, R=pM(2r0+1).
Since D>pM, this gives true lower/upper R,R+1 at e=+1 and R−1,R at e=−1, genuinely nonintegral.

## 2. True signs, rows, planes, and exact exceptional counts

A coordinate word is (binary label j∈{0,1}, guard label k∈{0,...,p−1}, passive tuple f). The active plane is fixed f with binary+guard physical axes active. A binary ROW within it has fixed (k,f). Baseline every row has one high label r0+1 and one low label r0. In guard row k=0, choose high binary label equal to parity of ordinary coordinate sum of f (thus switches whenever a path edge changes an inactive coordinate by ±1). In COMMON guard row k=1 choose binary0 high, in COMMON guard row k=2 choose binary1 high; remaining guard rows (if any) have any FIXED high binary pattern independent of f. This guarantees among the common rows both possible binary-high patterns.

For every such binary/guard/passive word with high indicator x∈{0,1},
    G_word=g−D0 x−Σ_neighbor x_other.
The exact size inequalities give true low gap≥g−H≥pM whenever x=0, true high kernel≥D0−g≥pM whenever x=1, and any high kernel≤D−g. These signs persist for the exceptional changes too.

The exact sum of gaps of each binary row (k,f) follows the actual central formula with binary width2 and guard+passive as its inactive tuple:
    S_row=2N0−(D0+1)R_row−Σ_(neighbor rows) R_neighbor,
where R_row=sum its two actual populations. At baseline R_row=2r0+1, so EVERY row gap is e, regardless of binary high pattern.

For e+ lower R and e− upper R keep baseline; all row gaps respectively +1 or −1.

For e+ upper R+1 upgrade the previously low binary label in row (0,f0) of a single root passive tuple f0; BOTH binary labels in that exceptional row are now high. Its row gap is 1−(D0+1)=−D0; every Hamming-neighbor row has gap0 (all other guard rows in the same root plane, and guard0 in each passive-neighbor plane). Others still +1. For e− lower R−1 downgrade that root row's previous high label; BOTH labels there low, its gap D0, neighbor rows0, others −1.
Thus the total gap of each nonroot passive plane at the exceptional count is e·b_f where
    b_f=p−1 if f passive-neighbors f0, b_f=p otherwise;
the root total is −e D0. These are genuine mixed-sign plane gaps. Total b_f over nonroots B=p(M−1)−Hperp, and D0−B=D−pM>0.

## 3. Real parity cross moves between planes, with common HIGH off-guard owner

Use the same reflected Hamiltonian path on the passive tuple product as GlobalParityCrossUnitMismatch, starting at f0=all zeros, consecutive edges change exactly one inactive coordinate by ±1 (so parity flips). For e+ upper send along its edges away from root the downstream sums of b_f; for e− lower reverse the edges. At every nonroot plane, incoming minus outgoing is b_f for upper, outgoing minus incoming b_f for lower. Root sends or receives total B≤D0, leaving extra root surplus/capacity unused. Every edge amount ≤p(M−1).

For a cross edge from f to f' send from its guard0 binary-high switching label j to the SAME active word (j,guard0) in the recipient plane. Parity flips, so that label is low there; at e+ root both high use original parity high, at e− root recipient both low. The true mover owner is at (j,guard1,f) if j=0 and (j,guard2,f) if j=1. This is a genuine off-moving physical GUARD-axis neighbor, and its active word is a COMMON HIGH in ALL planes. It differs from intended target by guard and passive edge coordinate, distance2. Its motion changes only the passive edge coordinate.

The projected cross derivative is exact as in the previous parity theorem but recalc on the TWO active axes. Mover terminal (j,selected common guard row,f') high, so moving core derivative projects zero. Every other passive-arm destination has same common high active word, also zero projected; j_passive replacement derivative0. Active binary replacement of that owner lands at a common LOW of the opposite binary label in the guard row, hence no high kernel at its source word (and same low label pattern everywhere). Active guard replacement to any other common guard row either has a low source, or a high that remains high in recipient; thus contributes no high kernel→low derivative. The sole potentially low recipient from a high source is guard0 with the parity-switching binary label j, exactly the designated incoming arm and target. Exceptional root modification preserves this uniqueness on the directed first/last edge. Therefore each actual cross mover has EXACTLY its assigned rank-one projected high coefficient to target radial, with no other-plane spill. Multiple moving labels from different sources cause no uncontrolled term.

## 4. Remaining within-plane row transport, exact signs and edges

After cross reservations from guard0 source/target words in a nonroot plane, its total remaining high supply equals total remaining low demand, because cross net cancels its plane gap. All COMMON guard rows k≥1 have binary row gap e unchanged by cross (at all nonroot planes even if neighbor f0: only guard0 row neighbors the exceptional row across passive axes). Hence remaining row0 gap is −(p−1)e, and every common row gap e. Row0 still has one high and one low (nonroot). Need manage these row imbalances INSIDE the active binary+guard plane.

For e+ upper, remaining row0 has high surplus p−1, and every common row low surplus1. For each common row k, if its fixed high binary pattern is opposite to row0's high pattern, send one guard-axis flow from row0's high label to row k's low same binary label. If its high pattern is SAME as row0, first use one unit from row0 high to a COMMON helper row of opposite high pattern (exists by fixed rows1,2), then one unit from that helper's high label to row k's same-label low (two actual guard-axis flow edges; these are separate true source/target words, not one abstract path motion). The helper receives and sends equal extra amount; each intended common row receives its necessary net1, row0 sends net p−1. Thus all row residual signs zero. For e− lower simply reverse those paths: each opposite-pattern edge also supports the reverse directed high-to-low guard edge (use the opposite source label). Every common row sends net1, row0 receives p−1. Local capacities hold because total row-guard flow incident in either direction at any word is ≤p−1 (one per intended destination along a path of length≤2, with a single chosen helper per opposite status). Cross flow incident at a word ≤p(M−1), so cross+guard obligations ≤pM−1, below every true local high/low capacity≥pM.

After these guard flows each binary row has exactly equal remaining high supply and low demand; pair its high and low by the actual one-step binary-axis move. At exceptional ROOT plane, common rows have gap0 and pair internally; special row0 has both high words at upper or both low words at lower and uses only its cross obligations. Remaining extra high surplus (upper) or low gap (lower) there is allowed because D0−B>0. No guard flows at root needed. At baseline lower e+ or upper e− simply use each binary row's direct high-low move to saturate correct side. Thus the FULL actual cross+within flows saturate all true low demands at upper or all true high kernels at lower.

## 5. Distinct actual slots, common probes, and global two-Schur composition

Cross movers from a given source plane use its chosen common high owner word in guard row1 or2, at most p(M−1) actual owner slots. For every within-plane flow (binary or guard axis), choose mover at a fixed cyclic shift +1 of the source's first passive coordinate (one exists). This differs by exactly one off-active axis. The word map is a permutation, so each physical mover word receives at most one source's within-flow outgoing count≤actual high kernel≤D−g. The same word may also host cross movers; r0≥D−g+pM ensures all role slots distinct globally. Every assigned target differs from its mover in TWO coordinates (the motion axis and the off-source axis). No duplicate classes. The true local coefficient and distant evaluation probes therefore satisfy simultaneous generic rank opens on ONE actual independent-core tuple for ALL designated units jointly.

Use exactly the two-Schur joint projection method of GlobalParityCrossUnitMismatch. The computed actual cross derivative B_C has rank n_C (product of onto cross coefficient map and independent cross target projected radials, §3), global kernel K_C and quotient Q_C split by original words and passive planes. Within coefficient probes restricted to K_C remain onto because ALL outgoing coefficient functionals were jointly independent; within target probes remain independent in Q_C because ALL assigned target radial classes jointly independent. All within moves are in the TWO active physical axes binary and guard, so by PrivacyFreeActivePlane their projected first-order map on these residual spaces has inactive plane blocks; individual plane polynomial specialization proves desired residual minor nonzero despite real other-plane spill, then common amplitudes yield all block ranks simultaneously. The map B_C+η B_I has rank≥n_C+n_I by the projected Schur derivative on its true residual K_C→Q_C, for some common η. Implement these exact amplitudes in the SAME actual full tangent polynomial owner deformation A(t) (cross movers passive one-axis, within movers active one-axis, all physical owners distinct). Its true projected first derivative is B_C+η B_I, giving actual rank≥central+n_C+n_I by the outer Schur derivative lemma.

Thus both true adjacent ordinary criticals R,R+1 or R−1,R are filled/independent in the genuine format (a,b,c,2,p,q_1,...,q_s), so every ordinary rank follows by adding/deleting marks. This covers the binary t/d=1/2 with arbitrary guard p≥3 and arbitrary remaining nonempty mixed list. If only binary active + single appended passive factor exists, the earlier UnitMismatchBezoutLine already covers d=2. All appended factors BINARY with ≥2 passive axes, arbitrary predefined full format, general mismatch, and true low-aspect core remain outside this proof.

## 6. Replay scope

Exact geometry-independent checks of true binary row/active-plane gaps, cross edge switching labels and common-high mover derivative destinations, one/two guard edge routing at every nonroot, final within-row transport and global slot allocation, for both signs and heterogeneous lists. No old tensor ranks or rank witnesses recomputed.

```python
#!/usr/bin/env python3
"""Binary guard exceptional ranks, actual cross edge labels and row transport."""
from itertools import product
from collections import Counter
from fractions import Fraction
def path_for(qs):
    path=[()]
    for q in qs:
        path=[f+(j,) for j in range(q) for f in (path if j%2==0 else path[::-1])]
    return path
def change(f,h,a):return f[:h]+(a,)+f[h+1:]
def hd(f,g):return sum(a!=b for a,b in zip(f,g))
def neighbors(f,qs):return [change(f,h,a) for h,q in enumerate(qs) for a in range(q) if a!=f[h]]
cases=crosses=guards=0
for p in [3,4,7,11]:
    for qs in [(2,),(3,),(2,3),(2,2,2),(3,2,2)]:
        path=path_for(qs);M=len(path);Hp=sum(q-1 for q in qs);H=p+Hp
        assert all(hd(f,g)==1 and (sum(g)-sum(f))%2 for f,g in zip(path,path[1:]))
        root=path[0];w=H+p*M+2
        a=1+2*w;z=w
        for e in [-1,1]:
            b=2*z*(a+H-2)-z-e;L=a+b-2;E=L+H;r0=a*b-E;c=r0+z
            D0=L+c;D=D0+H;N0=a*b*c;g=N0-r0*D
            assert 2*g-D==e and D>p*M and g-H>=p*M and D0-g>=p*M and r0>=D-g+p*M
            assert r0+2<=min(c,a*b-L)
            R=p*M*(2*r0+1);star=Fraction(2*p*M*N0,D)
            assert star==R+Fraction(p*M*e,D)
            for lower in [False,True]:
                high={(f,k):{sum(f)%2 if k==0 else 1 if k==2 else 0} for f in path for k in range(p)}
                exc=(e>0 and not lower) or (e<0 and lower)
                if exc:high[root,0]=({0,1} if e>0 else set())
                pop={(f,k,j):r0+int(j in high[f,k]) for f in path for k in range(p) for j in range(2)}
                gaps={}
                for f in path:
                    for k in range(p):
                        for j in range(2):
                            rw=pop[f,k,j]
                            incoming=pop[f,k,1-j]+sum(pop[f,h,j] for h in range(p) if h!=k)+sum(pop[ff,k,j] for ff in neighbors(f,qs))
                            G=N0-D0*rw-incoming;gaps[f,k,j]=G
                            assert G<=-p*M if j in high[f,k] else G>=p*M
                assert sum(pop.values())==R+(e if exc else 0)
                assert (sum(pop.values())<star if lower else sum(pop.values())>star)
                supply={u:max(-G,0) for u,G in gaps.items()}
                demand={u:max(G,0) for u,G in gaps.items()}
                load=Counter()
                def within(f,k1,j,f2,k2,j2,n):
                    # Both binary & guard changes allowed, one axis exactly.
                    assert f==f2 and int(k1!=k2)+int(j!=j2)==1
                    supply[f,k1,j]-=n;demand[f,k2,j2]-=n
                    shift=change(f,0,(f[0]+1)%qs[0])
                    load[shift,k1,j]+=n
                    assert min(supply[f,k1,j],demand[f,k2,j2])>=0
                if exc:
                    deficits=[0]+[p-(1 if hd(f,root)==1 else 0) for f in path[1:]]
                    assert sum(deficits)==p*(M-1)-Hp
                    for i in range(M-1):
                        n=sum(deficits[i+1:])
                        if not n:continue
                        f,ff=(path[i],path[i+1]) if e>0 else (path[i+1],path[i])
                        j=sum(f)%2;k=j+1
                        assert j in high[f,0] and j not in high[ff,0]
                        assert j in high[f,k] and j in high[ff,k]
                        # Exact potentially low destinations: only selected guard0 label.
                        assert all((j in high[f,h])==(j in high[ff,h]) for h in range(1,p))
                        assert 1-j not in high[f,k]
                        supply[f,0,j]-=n;demand[ff,0,j]-=n;load[f,k,j]+=n
                        assert min(supply[f,0,j],demand[ff,0,j])>=0
                        crosses+=1
                    for f in path[1:]:
                        src=next(iter(high[f,0]))
                        helper=1 if src==1 else 2
                        assert src not in high[f,helper]
                        for k in range(1,p):
                            route=[0,k] if src not in high[f,k] else [0,helper,k]
                            if e<0:route=route[::-1]
                            for i,jj in zip(route,route[1:]):
                                bit=next(iter(high[f,i]))
                                assert bit not in high[f,jj]
                                within(f,i,bit,f,jj,bit,1)
                                guards+=1
                for f in path:
                    for k in range(p):
                        for j in range(2):
                            n=min(supply[f,k,j],demand[f,k,1-j])
                            if n:within(f,k,j,f,k,1-j,n)
                assert (sum(supply.values())==0 if lower else sum(demand.values())==0)
                assert all(n<=pop[u] for u,n in load.items())
                cases+=1
print(f"PASS: {cases} binary guard rank profiles, {crosses} global cross edges, {guards} guard flows; exact saturation and slot bounds")
```

```
2155dba4fa05882d80f5eecd8250d1fb1ec73d9d393ecf44f01d354fdba635b0  -
PASS: 80 binary guard rank profiles, 208 global cross edges, 1586 guard flows; exact saturation and slot bounds
```
