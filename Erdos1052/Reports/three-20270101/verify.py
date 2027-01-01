from pathlib import Path
from math import gcd,prod
import json
if not __debug__:raise RuntimeError("assertions required")
cases,proof=json.loads(Path(__file__).with_name("proof.json").read_text())
seen={2}
def certify(p):
    if p in seen:return
    g,fs=proof[str(p)]
    assert p>=3 and prod(fs)==p-1
    for r in set(fs):
        assert 2<=r<p
        certify(r)
        assert gcd(pow(g,(p-1)//r,p)-1,p)==1
    assert pow(g,p-1,p)==1
    seen.add(p)
D={2:[],3:[]}
for q,d,x,y in cases:
    assert q in D and d>0 and x[-1]==y[-1]
    for path in x,y:
        for p in path:
            assert p>3
            certify(p)
        assert pow(q,d,path[0])==path[0]-1
        assert all((p+1)%r==0 for p,r in zip(path,path[1:]))
    r=x[-1]
    if x==y:
        assert (pow(q,d,r*r)+1)%(r*r)==0 if len(x)==1 else (x[-2]+1)%(r*r)==0
    else:
        assert (x[-2] if len(x)>1 else q)!=(y[-2] if len(y)>1 else q)
    D[q].append(d)
assert all(2**i in D[3] for i in range(3,12))
for q in (3,2):
    print(q,len(D[q]),D[q])
    print("survivors 1..96",[i for i in range(1,97) if not any(i%d==0 and i//d%2 for d in D[q])])
print("verified",len(cases),len(seen))
T={}
for q,d,rows in json.loads(Path(__file__).with_name("rows.json").read_text()):
    todo=[q**d+1]
    V=[]
    for i,fs in enumerate(rows):
        assert prod(fs)==todo[i]
        for p in fs:
            certify(p)
            if p>3:
                V.append(p)
                todo.append(p+1)
    assert len(todo)==len(rows)
    T[q,d]=V
def allowed(q):
    return [d for d in range(q-1,97) if not any(d%r==0 and d//r%2 for r in D[q])]
hits=[]
for a in allowed(2):
    for e in allowed(3):
        V=T[2,a]+T[3,e]
        if len(set(V))!=len(V):continue
        n=2**a*3**e*prod(V)
        if (2**a+1)*(3**e+1)*prod(p+1 for p in V)==2*n:
            hits.append((a,e,n))
assert hits==[(1,2,90)]
print("solutions",hits,"certified primes including 2",len(seen))
