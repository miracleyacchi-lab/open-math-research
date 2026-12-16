"""Genuine eight-row k=6 core replay over GF(1009); standard Python 3."""
from itertools import product
assert __debug__
P=1009
K=6
A=8
types=[(1,3),(3,10),(2,7),(3,11),(1,4)]
def rows(n,h,seed):
    def next_value():
        nonlocal seed
        seed=(seed*48271)%2147483647
        return seed%P
    return [([next_value() for _ in range(A)], [next_value() for _ in range(n)]) for _ in range(A*n-h)]

def rank(M):
    pivots={}
    for row in M:
        v={j:t%P for j,t in enumerate(row) if t%P}
        while v:
            i=min(v)
            if i not in pivots:
                inv=pow(v[i],P-2,P)
                pivots[i]={j:t*inv%P for j,t in v.items()}
                break
            a=v[i]
            for j,b in pivots[i].items():
                c=(v.get(j,0)-a*b)%P
                if c: v[j]=c
                elif j in v: del v[j]
    return len(pivots)

def test(st,tt,diag,seed):
    n,h=st
    m,k=tt
    src=rows(n,h,seed)
    dst=src if diag else rows(m,k,seed+2000)
    for w,items in ((n,src),(m,dst)):
        M=[[a*b for a in x for b in y] for x,y in items]
        for i in range(K):
            if rank(M+[[int(u==i and v==j) for u in range(A) for v in range(w)] for j in range(w)])!=len(M)+w:
                return None
    N=A*m*len(src)
    def emit(terms):
        row=[0]*N
        for j,u,v,t in terms:
            row[(j*A+u)*m+v]=t
        return row
    def eqs():
        for j,(x,y) in enumerate(src):
            for X,Y in dst:
                yield emit((j,u,v,X[u]*Y[v]) for u in range(A) for v in range(m))
            for v in range(m):
                yield emit((j,u,v,x[u]) for u in range(A))
            if diag:
                for u in range(A):
                    yield emit((j,u,v,y[v]) for v in range(m))
        for w in range(n):
            for i in range(K):
                for v in range(m):
                    yield emit((j,i,v,x[i]*y[w]) for j,(x,y) in enumerate(src))
            for i in range(K,A):
                for u in range(A):
                    for v in range(m):
                        yield emit((j,u,v,x[i]*y[w]) for j,(x,y) in enumerate(src))
    return (rank(eqs()),N)
for i,st in enumerate(types):
    for j,tt in enumerate(types):
        if abs(i-j)>1: continue
        for diag in ([0,1] if i==j else [0]):
            s=1
            z=test(st,tt,diag,s)
            assert z and z[0]==z[1]
            print(*st,*tt,diag,s,*z,flush=True)
