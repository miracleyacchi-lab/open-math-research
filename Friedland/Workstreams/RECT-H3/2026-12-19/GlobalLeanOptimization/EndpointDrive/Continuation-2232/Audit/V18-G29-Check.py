"""Verify the saved fixed schedule and leading terms without using the generator."""
import itertools,json
from collections import Counter,defaultdict
from pathlib import Path

S=json.loads(Path(__file__).with_name("V18-G29-Schedule.json").read_text())
a,b,c,R=S["format"]
E=a*b-R
L=a+b-2
n=S["owner_sizes"]
assert (a,b,c,R,E,L)==(25,47,75,608,567,70)
assert len(n)==c and sum(n)==R and Counter(n)=={8:67,9:8}
targets=set(range(c))
pairs=[tuple(p) for p in S["pairs"]]
mate={i:j for x,y in pairs for i,j in [(x,y),(y,x)]}
assert len(mate)==2*len(pairs)==40
assert all(x<y and n[x]==n[y] for x,y in pairs)
extras={int(i):j for i,j in S["extra"].items()}
assert set(extras)=={i for i in targets if n[i]==9}
assert len(set(extras.values()))==len(extras)==8
assert all(j not in (i,mate.get(i)) and j in targets for i,j in extras.items())
arrivals=[set() for _ in n]
part=[defaultdict(set) for _ in n]
seen_pairs=set()
assert sorted(item["source"] for item in S["schedule"])==sorted(targets)
for item in S["schedule"]:
    s=item["source"]
    reserve=tuple(item["reserved_edge"])
    colors={}
    piece_targets=set()
    all_edges=set(itertools.combinations(range(8),2))
    pair=item["pair"]
    for t,edges in item["portions"]:
        assert t in targets and s not in (t,mate.get(t))
        for edge in edges:
            x=tuple(edge)
            assert x in all_edges and x not in colors
            colors[x]=(t,)
        if reserve not in list(map(tuple,edges)): piece_targets.add(t)
    if pair is not None:
        p=tuple(pair)
        assert p in pairs and p not in seen_pairs and s not in p and reserve not in colors
        assert extras.get(s) not in p
        assert all(not any(t in p for t in ts) for ts in colors.values())
        seen_pairs.add(p); colors[reserve]=p
    assert set(colors)==all_edges and len(piece_targets)<=2
    levels=item["levels"]
    if levels==list(range(8)):
        v=[{i:colors[i,7]} if i<7 else {} for i in range(8)]
    else:
        assert levels==[0,1,2,3,4,4,5,5]
        t=colors[0,1]
        # The two same-leading blocks have separate first-order directions.
        coeff=[{0:tuple((j,l) for l in t)} if j else {} for j in levels]
        coeff[4][1]=tuple((1,l) for l in colors[4,5])
        coeff[6][1]=tuple((1,l) for l in colors[6,7])
    for i,j in all_edges:
        if levels==list(range(8)):
            # All powers distinct, lower-degree nonzero summand gives the edge direction.
            assert v[i][i]==colors[i,j]
        else:
            out=[]
            for k in (0,1):
                d=Counter(dict((l,q) for q,l in coeff[i].get(k,())))
                d.subtract(dict((l,q) for q,l in coeff[j].get(k,())))
                nz=sorted((l,m) for l,m in d.items() if m)
                if nz:
                    out=tuple(l for l,m in nz)
                    assert len({m for l,m in nz})==1
                    break
            assert out==colors[i,j], (s,i,j,out,colors[i,j])
        if colors[i,j]==tuple(pair or ()):
            assert (i,j)==reserve
            continue
        t,=colors[i,j]
        part[t][s].update((i,j))
        arrivals[t].update(((s,i,j),(s,j,i)))
assert seen_pairs==set(pairs)
for s,t in extras.items():
    part[t][s].update(range(9))
    arrivals[t].update((s,k,8) for k in range(8))
    arrivals[t].update((s,8,k) for k in range(8))
d=[E-m*(L-m+1) for m in n]
assert d==S["needed"]
assert len(S["padded"])==c
assert sum(S["padded"])-sum(d)==35
assert all(S["padded"][i]-di in (0,1) for i,di in enumerate(d))
for i, boxes in enumerate(S["boxes"]):
    assert len(arrivals[i])+int(i in mate)==S["padded"][i]
    actual=[(s,z) for s,z,*_ in boxes if s!=-1]
    assert len({s for s,_ in actual})==len(actual)
    assert {s:set(z) for s,z in actual}==part[i]
    assert sum(s==-1 and z==[0,1,2] for s,z,*_ in boxes)==int(i in mate)
    used=set(); assigned={}
    for s,z,u,v in boxes:
        w=len(z)
        assert 0<=u<=a-n[i]-w and 0<=v<=b-n[i]-w
        new=set(itertools.product(range(u,u+w),range(v,v+w)))
        assert not new & used
        used |= new
        if s==-1:
            # §8.103 normalized special rows: partner diagonal, donor l
            # diagonal, divided j diagonal, split coupled edge.
            cells=[(u,v),(u+1,v+1)]
            if i<mate[i]: cells.extend([(u+2,v),(u+1,v)])
            else: cells.extend([(u,v+2),(u,v+1)])
            for k,q in enumerate(cells): assigned[(s,k,k)]=q
        else:
            for p_,j in enumerate(z): assigned[(s,j,j)]=(u+p_,v+p_)
            for p_,j in enumerate(z):
                for q_,k in enumerate(z):
                    if (s,j,k) in arrivals[i]: assigned[(s,j,k)]=(u+p_,v+q_)
    # Keep all diagonal conditions; where padded by one, discard one cross.
    # For paired endpoints, two foreign diagonals plus the divided diagonal
    # combine with the split shared-edge equation in the special 3x3 box.
    capacity=(a-n[i])*(b-n[i])
    assert (R-n[i])+d[i]==capacity
    if S["padded"][i]>d[i]:
        del assigned[sorted(arrivals[i])[0]]
    assert len(assigned)==len(set(assigned.values()))
    used_diagonals=sum(len(z) for s,z,*_ in boxes if s!=-1)+(3 if i in mate else 0)
    assert len(assigned)==used_diagonals+d[i]
    # All other diagonal-test marks are free in this slice's raw space.
    # Assign them to distinct remaining coordinate cells for this
    # specialized minor; this is not a common simultaneous raw point.
    vacant=set(itertools.product(range(a-n[i]),range(b-n[i])))-set(assigned.values())
    assert len(vacant)==R-n[i]-used_diagonals
print("75 schedules, 608 marks, 20 paired blocks, all leading supports and per-slice coordinate completions checked")
