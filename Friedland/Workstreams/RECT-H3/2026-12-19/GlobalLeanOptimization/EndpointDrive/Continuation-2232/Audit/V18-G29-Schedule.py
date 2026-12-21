"""One explicit finite instance of V18 §8.98–104, not a Lean proof."""
from collections import Counter
from itertools import combinations
from json import dumps
from pathlib import Path

def match(choices):
    assigned = {}
    def visit(i, seen):
        for j in choices[i]:
            if j not in seen:
                seen.add(j)
                if j not in assigned or visit(assigned[j], seen):
                    assigned[j] = i
                    return True
        return False
    for i in range(len(choices)):
        assert visit(i, set()), i
    return {i: j for j, i in assigned.items()}

def edges_for(h):
    """h is the smaller undirected portion; the last edge is independent."""
    full = set(combinations(range(8), 2))
    reserve = (6, 7)
    if h == 1:
        return {(4, 5)}, full - {reserve, (4, 5)}, reserve, [0, 1, 2, 3, 4, 4, 5, 5]
    for mask in range(64):
        if sum(7 - i for i in range(6) if mask >> i & 1) == h:
            small = {e for e in full if e[0] < 6 and mask >> e[0] & 1}
            return small, full - small - {reserve}, reserve, list(range(8))
    raise ValueError(h)

def square_pack(squares, a, b):
    """Try shelf packing first, then exact integer grid placement."""
    order = sorted(squares, key=lambda p: (-len(p[1]), p[0]))
    shelves = []
    found = {}
    for key, slots in order:
        n = len(slots)
        for j, (top, depth, used) in enumerate(shelves):
            if n <= depth and used+n <= b:
                found[key] = (top,used); shelves[j] = (top,depth,used+n); break
        else:
            top = sum(x[1] for x in shelves)
            if top+n > a:
                break
            shelves.append((top,n,n)); found[key] = (top,0)
    if len(found) == len(order):
        return found
    rows = [0]*a
    found = {}
    def place(i):
        if i == len(order): return True
        key, slots = order[i]
        n = len(slots)
        if i == 0: candidates = [(0,0)]
        else: candidates = ((r,c) for r in range(a-n+1) for c in range(b-n+1))
        for r,c in candidates:
            mask = (2**n-1)<<c
            if any(rows[x]&mask for x in range(r,r+n)): continue
            for x in range(r,r+n): rows[x] ^= mask
            found[key] = (r,c)
            if place(i+1): return True
            for x in range(r,r+n): rows[x] ^= mask
        return False
    assert place(0), (a,b,order)
    return found

def build():
    a,b,c=25,47,75
    L=a+b-2
    E=a*b*L//(L+c)
    r=a*b-E
    s,Y=divmod(E,L)
    v=(c*Y+L-1)//L
    x=v*L-c*Y
    assert (L,E,r,s,Y,v,x)==(70,567,608,8,7,8,35)
    size=[s]*(c-v)+[s+1]*v
    demand=[E-n*(L-n+1) for n in size]
    padded=[z+(i<x) for i,z in enumerate(demand)]
    odds=[i for i,z in enumerate(padded) if z%2]
    pairs=list(zip(odds[::2],odds[1::2]))
    partners={i:j for pair in pairs for (i,j) in (pair,pair[::-1])}
    assert all(size[i]==size[j] for i,j in pairs)
    extra={i:j for i,j in zip(range(c-v,c),range(v))}
    assert all(i!=j and partners.get(i)!=j for i,j in extra.items())
    left=[z-2*s*(i in extra.values())-(i in partners) for i,z in enumerate(padded)]
    assert min(left)>=0 and all(z%2==0 for z in left)
    normal=[]
    for i,z in enumerate(left):
        normal.extend([i]*((z+55)//56))
    normal=normal[:c-len(pairs)]
    assert len(normal)==c-len(pairs)
    for i in normal: left[i]-=2
    assert all(z>=0 for z in left) and sum(left)==c*54
    pieces=[]
    while len(pieces)<c:
        T=54
        short=sorted((z,i) for i,z in enumerate(left) if 0<z<T)
        large=sorted((z,i) for i,z in enumerate(left) if z>=T)
        if not short:
            _,i=large[-1]; row=[(i,T)]
        else:
            u,i=short[0]
            if u>T//2 and len(short)>1: _,j=short[1]
            else: _,j=large[-1]
            row=[(i,u),(j,T-u)]
        for i,t in row:
            assert 0<t<=left[i] and t%2==0
            left[i]-=t
        pieces.append(row)
    assert sum(left)==0
    pairslots=match([[i for i,p in enumerate(pieces) if all(t not in pair for t,_ in p)] for pair in pairs])
    paired={j:pairs[i] for i,j in pairslots.items()}
    reserved=dict(zip([i for i in range(c) if i not in paired],normal))
    choices=[]
    for i,p in enumerate(pieces):
        ordinary=[t for t,_ in p]+([reserved[i]] if i in reserved else [])
        forbidden=set(ordinary)|{partners[t] for t in ordinary if t in partners}
        if i in paired:
            forbidden.update(paired[i]);forbidden.update(t for t,g in extra.items() if g in paired[i])
        choices.append([t for t in range(c) if t not in forbidden])
    sources=match(choices)
    received=[Counter() for _ in range(c)]
    fans=[{} for _ in range(c)]
    schedule=[]
    for i,p in enumerate(pieces):
        d=sources[i]
        p=sorted(p,key=lambda x:(x[1],x[0]))
        if len(p)==1:
            sm,bg,res,levels=edges_for(0); sent=[(p[0][0],bg)]
        else:
            sm,bg,res,levels=edges_for(p[0][1]//2)
            sent=[(p[0][0],sm),(p[1][0],bg)]
        assert set.union(sm,bg,{res})==set(combinations(range(8),2)) and len(sm)+len(bg)+1==28
        if i in reserved: sent.append((reserved[i],{res}))
        for t,es in sent:
            received[t][d]+=2*len(es)
            fans[t].setdefault(d,set()).update(x for e in es for x in e)
        if i in paired:
            for t in paired[i]: received[t][-1]+=1
        schedule.append(dict(source=d,portions=[(j,sorted(es)) for j,es in sent],reserved_edge=res,pair=paired.get(i),levels=levels))
    for i,j in extra.items():
        received[j][i]+=2*s
        fans[j].setdefault(i,set()).update(range(s+1))
    assert [sum(x.values()) for x in received]==padded
    boxes=[]
    for i,fan in enumerate(fans):
        assert i not in fan and partners.get(i) not in fan
        groups=[(g,sorted(zs)) for g,zs in fan.items()]
        if i in partners: groups.append((-1,[0,1,2]))
        placement=square_pack(groups,a-size[i],b-size[i])
        touched=set(); row=[]
        for key,slots in groups:
            u,v=placement[key]; n=len(slots)
            sq={(i,j) for i in range(u,u+n) for j in range(v,v+n)}
            assert not touched & sq and u+n<=a-size[i] and v+n<=b-size[i]
            touched.update(sq); row.append((key,slots,u,v))
        boxes.append(row)
    return dict(format=[a,b,c,r],owner_sizes=size,needed=demand,padded=padded,
                pairs=pairs,extra=extra,schedule=schedule,boxes=boxes)

if __name__=="__main__":
    data=build()
    print("slices",len(data['owner_sizes']),"marks",sum(data['owner_sizes']),"parity pairs",len(data['pairs']))
    print("box count",max(map(len,data['boxes'])),"max area",max(sum(len(labels)**2 for _,labels,_,_ in row) for row in data['boxes']))
    Path(__file__).with_name("V18-G29-Schedule.json").write_text(dumps(data,separators=(',',':'))+'\n',encoding='utf-8')
