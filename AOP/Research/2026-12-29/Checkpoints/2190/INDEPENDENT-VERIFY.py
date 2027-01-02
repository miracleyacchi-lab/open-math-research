# Independent fixed role validation and reachable-capacity DP, no rank or forest discovery.
from pathlib import Path
from collections import defaultdict,Counter
import sys,json,math,hashlib
D=Path(sys.argv[1])
def read(n):return json.loads((D/n).read_text())
def coord(v,ds):
    r=[]
    for d in ds:r.append(v%d);v//=d
    assert v==0
    return r
def nei(a,b,ds):return sum(x!=y for x,y in zip(coord(a,ds),coord(b,ds)))==1
def verify_role(desc,u,ds,C,role):
    g=sum(v-1 for v in ds);P=math.prod(ds)
    assert C==g+1 and len(ds)==6 and tuple(ds[:2])==(2,2)
    kind=desc[0]
    if kind=='forest':
        f=read(desc[1]);assert f['dims']==ds and f['H']==f['T']==u and f['C']==C and f['role']==role
        Z=set(f['centers']);assert len(Z)==u
        owners=defaultdict(set)
        for z in Z:
            for v in range(P):
                if nei(v,z,ds):assert v not in Z;owners[v].add(z)
        assert sum(map(len,owners.values()))==g*u
        used=set();own=[]
        for group in f['groups']:
            S=set(group);assert len(S)==len(group)>0 and not S&(used|Z)
            cc={next(iter(S))}
            while True:
                new={v for v in S-cc if any(nei(v,z,ds) for z in cc)}
                if not new:break
                cc|=new
            assert cc==S
            o=set()
            for v in S:assert not o&owners.get(v,set());o|=owners.get(v,set())
            assert len(o)<=C;own.append(o);used|=S
        assert len(own)==u and set(owners)<=used and sum(map(len,own))==g*u
        ext=f['extra'];assert ext['axes']==[0,1]
        if role=='D':
            if 'corners' in ext:
                ys=ext['corners'];assert len(ys)==4;z=min(ys)
                assert z%4==0 and set(ys)==set(range(z,z+4))
            else:
                x,y,z=ext['path'];ys=[x,y,z];assert x^y==1 and y^z==2
            assert not set(ys)&(Z|used)
        else:
            q,y,j=ext['q'],ext['y'],ext['group']
            assert q in Z and q^y==3 and y in f['groups'][j] and q not in own[j] and len(own[j])<C
    elif kind=='direct':
        m=desc[1];assert m==u//g and 1<=m<=2 and u<=m*C and P-2*u>=4
        if role=='R':assert u>g and (u>m*g or m>=2 and u<=m*C-1)
    elif kind=='split':
        _,i,d,a,r=desc;g0=g-d+1;P0=P//d;v=a+(r>0)
        assert 2<=i<6 and ds[i]==d and divmod(u,d)==(a,r)
        assert a>=g0 and v<=C and P0-2*v>=4 and u<=(d+1)*a
        if role=='R':assert v>=g0+1 and u+1<=(d+1)*v
    else:assert False
parent=read('PARENTS.json');roster=read('PARENT-ROSTER.json');unresolved=read('OPEN-PARENTS.json')
def key(x):return (tuple(x[0]),*x[1:4])
assert len(parent)==14 and len(unresolved)==7 and set(map(key,parent))|set(map(key,unresolved))==set(map(key,roster)) and not set(map(key,parent))&set(map(key,unresolved))
for ds,H,C,T,Drole,Rrole in parent:
    G=sum(x-1 for x in ds);assert len(ds)==7 and ds[:3]==[2,2,2] and H==T and H%2 and C==G
    verify_role(Drole,H//2,ds[1:],C,'D');verify_role(Rrole,H//2+1,ds[1:],C,'R')
# Independent fixed endpoint union, author optimal DP replaced by reachability of all t.
pack=defaultdict(set)
for ds,H,C,T,*_ in read('PRIOR/SMALL-MODERATE-ACCEPTED-PACKETS.json')+read('PRIOR/NEW-FOREST-KEYS.json')+parent:pack[tuple(ds),H].add((C,T))
for x in read('PRIOR/LIFTED.json'):pack[tuple(x['dims']),x['H']].add((x['C'],x['t']))
prior=read('PRIOR/REMAINING-ENDPOINTS.json');assert len(prior)==29 and len(set(map(key,prior)))==29
claimed={key(x):x for x in read('COMPLETED-ENDPOINTS.json')};bad=set(map(key,read('REMAINING-ENDPOINTS.json')))
assert len(claimed)==15 and len(bad)==14 and set(claimed)|bad==set(map(key,prior)) and not set(claimed)&bad
for ds,H,C,n in prior:
    P=math.prod(ds);G=sum(v-1 for v in ds)
    assert n==P-H and abs(n*(G+C)-P*C)<G+C
    hi=n*G>=H*C;choices=[(c,t) for c,t in pack[tuple(ds),H] if (t*G>=c*H if hi else t*G<=c*H)]
    sets=[{0}]+[set() for _ in range(C)]
    for j in range(1,C+1):
        for c,t in choices:
            if c<=j:
                # For lower keep all reachable until they reach n or exceed; for upper no need values>n.
                sets[j].update((v+t if hi else min(n,v+t)) for v in sets[j-c] if not hi or v+t<=n)
    ok=bool(sets[C]) if hi else n in sets[C]
    assert ok==(key((ds,H,C,n)) in claimed)
    if ok:
        _,_,_,_,sg,total,parts=claimed[key((ds,H,C,n))]
        assert sg==hi and sum(c*m for (c,t),m in parts)==C and sum(t*m for (c,t),m in parts)==total
        assert all((c,t) in choices and m>=1 for (c,t),m in parts)
        assert total<=n if hi else total>=n
print('PASS 14 actual parent roles, exact prior29 union15+14, independent same-sign capacity reachability')
