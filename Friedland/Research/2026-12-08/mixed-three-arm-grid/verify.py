import numpy as np
from random import Random

def rank(M,p):
    A=np.array(M,dtype=np.int64).copy()%p
    nr,nc=A.shape;i=0
    for j in range(nc):
        v=np.flatnonzero(A[i:,j]);
        if not len(v):continue
        v=int(v[0])+i
        A[[i,v]]=A[[v,i]]
        A[i,j:]=A[i,j:]*pow(int(A[i,j]),-1,p)%p
        A[i+1:,j:]=(A[i+1:,j:]-A[i+1:,j,None]*A[i,j:])%p
        i+=1
        if i==nr:break
    return i

def mat(d,b,c,k,l,s,seed):
    rng=Random(seed);vec=lambda n:np.array([rng.randrange(1,101) for _ in range(n)],dtype=np.int64)
    E=np.eye(d,dtype=np.int64);B=np.eye(b,dtype=np.int64);C=np.eye(c,dtype=np.int64)
    v=[]
    for _ in range(k):
        x,y=vec(d),vec(b);v.extend(np.einsum('i,j,k->ijk',x,y,z).ravel() for z in C)
    for _ in range(l):
        x,z=vec(d),vec(c);v.extend(np.einsum('i,j,k->ijk',x,y,z).ravel() for y in B)
    for _ in range(s):
        y,z=vec(b),vec(c);v.extend(np.einsum('i,j,k->ijk',x,y,z).ravel() for x in E)
    return np.asarray(v,dtype=np.int64).reshape(-1,d*b*c).T

def f2(b,c,k,l,s):
    k=min(k,2*b);l=min(l,2*c)
    U=max(0,b-k);V=max(0,c-l);K=min(k,2*b-k);L=min(l,2*c-l)
    N=2*U*V+K*V+L*U;M=max(V if K else 0,U if L else 0)
    return 2*b*c-max(0,N-2*s,U*V+M-s)

if __name__=='__main__':
    rng=Random(20261208);cases=set()
    for b in range(1,6):
      for c in range(1,6):
        for k in range(2*b+2):
          for l in range(2*c+2):
            # include sharp boundary s and a few arbitrary points
            kk=min(k,2*b);ll=min(l,2*c);u=max(0,b-kk);v=max(0,c-ll);K=min(kk,2*b-kk);L=min(ll,2*c-ll)
            N=2*u*v+K*v+L*u;M=max(v if K else 0,u if L else 0);s0=max((N+1)//2,u*v+M)
            for s in {max(0,s0-1),s0,rng.randrange(b*c+2)}:cases.add((b,c,k,l,s))
    # deterministic stratified sample, including every p,q and over/under case
    cases=sorted(cases); rng.shuffle(cases);cases=cases[:2400]
    for prime in (1009,1013):
      fail=[]
      for i,(b,c,k,l,s) in enumerate(cases):
        n=rank(mat(2,b,c,k,l,s,800000+i),prime);want=f2(b,c,k,l,s)
        if n!=want:fail.append((b,c,k,l,s,n,want))
      print('two-dimensional',prime,'total',len(cases),'fails',len(fail),fail[:15],flush=True)
    for b in range(2,6):
      for c in range(2,6):
        s=(b*c+2)//3;A=mat(3,b,c,b,c,s,1000+10*b+c)
        print('three-dimensional',b,c,s,[rank(A,prime) for prime in (1009,1013)],'target',3*b*c,flush=True)
