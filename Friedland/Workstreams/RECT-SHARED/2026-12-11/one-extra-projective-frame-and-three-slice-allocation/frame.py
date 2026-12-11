"""Explicit integral factors for all e>=4,T=e+1,x,y>=T."""
import numpy as np

def tensor(x,y,z):return np.einsum('i,j,k->ijk',x,y,z).ravel()
def core_probes(e,x,y):
    B=np.eye(x,dtype=np.int64);C=np.eye(y,dtype=np.int64);m=e-2
    for i in range(1,e+1):
        for j in range(1,e+1):
            if i==j or (i,j) in ((1,2),(2,1)):continue
            u=B[i]+B[0];v=C[j]+C[0]
            if i>=3 and j>=3:
                if m==2:
                    if (i,j)==(3,4):u=u+2*B[1];v=v+3*C[2]
                    elif (i,j)==(4,3):u=u+3*B[2];v=v+2*C[1]
                elif (j-3)==(i-3+1)%m:u=u+2*B[1];v=v+3*C[2]
                elif (j-3)==(i-3-1)%m:u=u+3*B[2];v=v+2*C[1]
            yield u,v
def probes(e,x,y):
    T=e+1;B=np.eye(x,dtype=np.int64);C=np.eye(y,dtype=np.int64)
    yield from core_probes(e,x,y)
    for i in range(T,x):
        for j in range(T,y):yield B[i],C[j]
    slots=[]
    for j in range(T,y):
        s=len(slots)%e+1;ids=[i for i in range(T) if i!=s]
        for i in ids[1:]:yield B[i]-B[ids[0]],C[j]
        slots.append((s,j,'right'))
    for i in range(T,x):
        s=len(slots)%e+1;ids=[j for j in range(T) if j!=s]
        for j in ids[1:]:yield B[i],C[j]-C[ids[0]]
        slots.append((i,s,'left'))
    for start in range(0,len(slots),e):
        group=slots[start:start+e];w=len(group)
        def make(coeffs):
            u=np.zeros(x,dtype=np.int64);v=np.zeros(y,dtype=np.int64)
            for (i,j,side),coef in zip(group,coeffs):
                if side=='right':u[i]=1;v[j]=coef
                else:u[i]=coef;v[j]=1
            return u,v
        for i in range(1,w):
            coef=np.zeros(w,dtype=np.int64);coef[0]=-1;coef[i]=1
            yield make(coef)
        if w<e:
            coef=np.zeros(w,dtype=np.int64);coef[0]=1
            yield make(coef)
def build(e,x,y):
    T=e+1;assert e>=4 and min(x,y)>=T
    A,B,C=[np.eye(k,dtype=np.int64) for k in (e,x,y)]
    cols=[]
    for i,z in enumerate([np.ones(e,dtype=np.int64),*A]):
        cols.extend(tensor(a,B[i],C[i]) for a in A)
        cols.extend(tensor(z,b,C[i]) for b in B)
        cols.extend(tensor(z,B[i],c) for c in C)
    base=len(cols);D=e*x*y-T*(e+x+y-2)
    pairs=list(probes(e,x,y));assert len(pairs)==(D+e-1)//e
    for u,v in pairs:cols.extend(tensor(a,u,v) for a in A)
    return np.array(cols,dtype=np.int64).T,base,D
def rank(M,p):
    A=np.array(M,dtype=np.int64,copy=True)%p;k=0
    for j in range(A.shape[1]):
        if k==A.shape[0]:break
        ids=np.flatnonzero(A[k:,j])
        if not len(ids):continue
        i=int(ids[0])+k;A[[k,i]]=A[[i,k]]
        A[k,j:]=A[k,j:]*pow(int(A[k,j]),-1,p)%p
        A[k+1:,j:]=(A[k+1:,j:]-A[k+1:,j,None]*A[k,j:])%p
        k+=1
    return k
if __name__=='__main__':
    profiles=[]
    for e in range(4,11):profiles.extend(((e,e+1,e+1),(e,e+2,e+3)))
    profiles.extend(((4,5,10),(4,10,5),(4,8,9),(5,9,10),(6,10,12),(7,12,13),(8,14,15),(4,6,6)))
    for e,x,y in profiles:
        M,base,D=build(e,x,y);E=(D+e-1)//e;es=sorted(set((0,E//2,D//e,E)))
        exp=[e*x*y-max(0,D-e*t) for t in es]
        for p in (1009,1013):
            got=[rank(M[:,:base+e*t],p) for t in es]
            assert got==exp
            print((e,x,y),p,es,got,flush=True)
