"""Generate only candidate packet receipts; exact arithmetic and the existing
physical theorem, not solver status, determine acceptance."""
import itertools, json, sys
from pathlib import Path
from collections import Counter
import numpy as np
from scipy.sparse import lil_matrix
from scipy.optimize import milp, Bounds, LinearConstraint

def candidate(a,b):
    L=a+b-2; c=L+3; r=(a*b*c+L+c-1)//(L+c); E=a*b-r
    s=max(i for i in range(a) if i*(L-i+1)<=E)
    return (r,s,E,L,c)

def solve(a,b,r,c):
    M=[(i+1)*r//a-i*r//a for i in range(a)]
    d=[M[i]+M[(i+1)%a]-b for i in range(a)]
    e=[c-M[g]-M[(g-1)%a] for g in range(a)]
    X=[max(0,(b-M[g])*e[g]+M[g]+M[(g-1)%a]-r) for g in range(a)]
    assert min(d)>=0 and max(d)<3 and max(M)<=b and min(e)>=5
    if sum(X)>sum(M[i]*d[i] for i in range(a)): return
    edge=[(i,g) for i,g in itertools.product(range(a),repeat=2) if g not in (i,(i+1)%a)]
    n=len(edge); cols=2*n+3*a
    rows=[]
    def row(xs,lo,hi): rows.append((xs,lo,hi))
    def slot(g,k): return 2*n+3*g+k
    for j,(i,g) in enumerate(edge):
        row({j:1,n+j:-M[i]},-np.inf,0)
        row({j:1,n+j:-(d[i]+1)},0,np.inf)
    for i in range(a):
        row({j:1 for j,(t,g) in enumerate(edge) if t==i},M[i],M[i])
    for g in range(a):
        row({j:d[i] for j,(i,v) in enumerate(edge) if v==g},X[g],np.inf)
        row({slot(g,k):k+1 for k in range(3)},-np.inf,b-M[g])
        for k in range(3):
            rr={j:1 for j,(i,v) in enumerate(edge) if v==g and d[i]==k}
            rr[slot(g,k)]=-e[g]
            row(rr,-np.inf,0)
    A=lil_matrix((len(rows),cols))
    for k,(xs,lo,hi) in enumerate(rows):
        for j,v in xs.items(): A[k,j]=v
    bounds=Bounds(np.zeros(cols),np.asarray([M[i] for i,g in edge]+[1]*n+[b]*(3*a)))
    z=milp(np.zeros(cols),integrality=np.ones(cols),bounds=bounds,
           constraints=LinearConstraint(A.tocsr(),[x[1] for x in rows],[x[2] for x in rows]),
           options={"time_limit":float(sys.argv[2]),"mip_rel_gap":0})
    if z.x is None: return
    vals=[int(round(x)) for x in z.x[:n]]
    js=[(i,g,v) for (i,g),v in zip(edge,vals) if v]
    # Exact independent checks which the Lean receipt replays.
    assert all(sum(v for t,g,v in js if t==i)==M[i] for i in range(a))
    assert all(v>=d[i]+1 for i,g,v in js)
    for g in range(a):
        q=[sum(v for i,t,v in js if t==g and d[i]==k) for k in range(3)]
        assert sum(k*q[k] for k in range(3))>=X[g]
        assert sum((k+1)*((q[k]+e[g]-1)//e[g]) for k in range(3))<=b-M[g]
    return js

pat=[]
for a in range(13,25):
 for b in range(a,65):
    r,s,E,L,c=candidate(a,b)
    if r%a and r!=(a*(2*b+3)+3)//4 and s>=6 and E<=s*L and r<s*c:
        pat.append((E!=s*(L-s+1),a,b,r,c))
pat.sort()
out=Path(sys.argv[1])
known=set()
for f in sys.argv[5:]:
    for l in Path(f).read_text().splitlines():
        a,b,*_=json.loads(l)
        known.add((a,b))
for q,(neq,a,b,r,c) in enumerate(pat):
    if len(sys.argv)>4 and q<int(sys.argv[4]):continue
    if q>=int(sys.argv[3]):break
    if (a,b) in known:continue
    x=solve(a,b,r,c)
    print(a,b,r,neq,len(x or []),flush=True)
    if x:
        with out.open("a") as f: f.write(json.dumps((a,b,r,x))+"\n")
