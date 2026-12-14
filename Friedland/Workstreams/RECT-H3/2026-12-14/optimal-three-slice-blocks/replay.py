# Fixed finite base certificates: standard-library exact modular arithmetic.
from random import Random
P=1009

def plane(t): return [(-t,1,0),(-t*t,0,1)]
def line(t,u): return [(t*u*u-t*t*u,t*t-u*u,u-t)]
def data(kind,n,u,v):
    if kind=='cross': return n,u,[(i,j,w) for i in range(n) for j in range(u) for w in line(i+1,n+j+1)]
    if kind=='strip': return n,u,[(i,j,w) for i in range(n) for j in range(u) for w in plane(i+1)]
    cells=[]
    for i in range(n+u):
        for j in range(n+v):
            if i<n and j<n:
                if i!=j: cells += [(i,j,w) for w in line(i+1,j+1)]
            elif i<n or j<n: cells += [(i,j,w) for w in plane(min(i,j)+1)]
    return n+u,n+v,cells

def rank_minor(M):
    M=[list(map(lambda x:x%P,row)) for row in M]; d=0; det=1
    for j in range(len(M[0])):
        p=next((i for i in range(d,len(M)) if M[i][j]),None)
        if p is None:continue
        M[d],M[p]=M[p],M[d]; z=M[d][j]; det=det*z%P
        M[d]=[x*pow(z,-1,P)%P for x in M[d]]
        for i in range(d+1,len(M)):
            f=M[i][j]; M[i]=[(x-f*y)%P for x,y in zip(M[i],M[d])]
        d+=1
        if d==len(M):break
    return d,det

cases=[('cross',3,n,0) for n in (3,4,5)]+[('strip',n,3,0) for n in (4,5)]+[('core',n,u,v) for n in (3,4,5) for u in range(3) for v in range(u,3)]
for case in cases:
    A,B,C=data(*case); D=len(C); q=(D+2)//3
    seed={('cross',3,3,0):1732,('core',3,0,0):1730}.get(case,1729)
    rng=Random(seed)
    X=[[rng.randrange(7) for i in range(A)] for t in range(q)]
    Y=[[rng.randrange(7) for j in range(B)] for t in range(q)]
    M=[[X[t][i]*Y[t][j]*w[k] for i,j,w in C] for t in range(q) for k in range(3)]
    r,d=rank_minor(M)
    assert r==D,case
    print(case,'dim',D,'marks',q,'rank',r,'seed',seed,'pivot_product_mod1009',d)
