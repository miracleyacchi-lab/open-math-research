"""Independent tree enumeration and integer cross-multiplication replay."""
from itertools import product,combinations,combinations_with_replacement
from math import prod
N=[[(2,1),(3,1)],[(2,2),(3,1),(5,1)],[(2,1),(3,2),(5,1)],[(2,6),(3,1),(5,1),(7,1),(13,1)],[(2,18),(3,1),(5,4),(7,1),(11,1),(13,1),(19,1),(37,1),(79,1),(109,1),(157,1),(313,1)]]
def vp(x,p):
    z=0
    while x%p==0:x//=p;z+=1
    return z
# No determinant algorithm here: enumerate directed trees, reject cycles.
def trees(A,r):
    m=len(A);I=[i for i in range(m) if i!=r];t=0;trials=0
    for picks in product(*[[j for j in range(m) if A[i][j]>0 and j!=i] for i in I]):
        D=dict(zip(I,picks));ok=True;trials+=1
        for i in I:
            seen=set()
            while i!=r:
                if i in seen:ok=False;break
                seen.add(i);i=D[i]
            if not ok:break
        if ok:t+=prod(A[i][D[i]] for i in I)
    return t,trials
ntrial=0;minor=0;station=0;subset=0
for pairs in N:
    p=[q for q,e in pairs];e=[e for q,e in pairs];m=len(p);r=p.index(2)
    C=[q**d+1 for q,d in pairs]
    A=[[vp(x,q) for x in C] for q in p]
    assert all(prod(q**A[i][j] for i,q in enumerate(p))==C[j] for j in range(m))
    assert all(sum(A[i])==e[i]+(i==r) for i in range(m))
    T=[]
    for i in range(m):
        z,n=trees(A,i);T.append(z);ntrial+=n
    assert min(T)>0
    for i in range(m):
        assert sum(T[j]*A[j][i] for j in range(m))==T[i]*(e[i]+(i==r));station+=1
        if i!=r:assert p[i]**T[r]<2**T[i]
    # Principal grounded minor = weighted forests reaching outside U.
    if 5 in p and all(d==1 for q,d in pairs if q not in (2,5)):
        f=p.index(5);P=[i for i in range(m) if i not in (r,f)]
        parent={i:next(j for j in range(m) if A[i][j]) for i in P}
        def path(i):
            s=[i]
            while s[-1] in parent:s.append(parent[s[-1]])
            return s
        for k in range(m):
            for tup in combinations([i for i in range(m) if i!=r],k):
                U=set(tup);exits=0
                for picks in product(*[[j for j in range(m) if A[i][j]] for i in tup]):
                    D=dict(zip(tup,picks));ok=True
                    for i in tup:
                        seen=set()
                        while i in U:
                            if i in seen:ok=False;break
                            seen.add(i);i=D[i]
                        if not ok:break
                    if ok:exits+=prod(A[i][D[i]] for i in tup)
                w=sum(A[f][i] for i in P if path(i)[-1]==f and set(path(i))<=U)
                assert exits==(e[f]-w if f in U else 1);minor+=1
    # Check all subset ratio pairs have distinct valuations off 2, except empty/full.
    seen={}
    for bits in range(1<<m):
        v=tuple(sum((A[i][j]-(e[i] if i==j else 0)) for j in range(m) if (bits>>j)&1) for i in range(m) if i!=r)
        if v in seen:assert seen[v]==0 and bits==(1<<m)-1
        seen[v]=bits;subset+=1
    print('trees',p,T)
# Exact independent gap checks without Fraction.
D=[1]
for k in range(1,7):D.append((4*D[-1])**k)
c=0
for k in range(5):
    for r in range(k+1):
        for a in combinations_with_replacement(range(3,34,2),r):
            b=prod(a);z=prod(x+1 for x in a);assert z!=2*b
            if z<2*b:assert (2*b-z)*D[k]>=b;c+=1
assert D[4]==2**128 and D[5]==2**650
print('tree selections',ntrial,'stationarity',station,'grounded choices',minor,'subset valuation vectors',subset,'odd-product gaps',c)
print('PASS')
