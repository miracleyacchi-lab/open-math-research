"""Exact marked-slice quotient verification and independent GF(2)/GF(3) witnesses."""
from itertools import product
from math import prod
import random
import numpy as np

class Basis:
    def __init__(self,n,p):self.n=n;self.p=p;self.rows=[];self.piv=[]
    def add(self,v):
        v=np.asarray(v,dtype=np.int64)%self.p
        for j,row in zip(self.piv,self.rows):
            if v[j]:v=(v-v[j]*row)%self.p
        nz=np.flatnonzero(v)
        if not len(nz):return 0
        j=int(nz[0]);self.rows.append(v*pow(int(v[j]),-1,self.p)%self.p);self.piv.append(j);return 1
    def extend(self,vs):return sum(self.add(v) for v in vs)
    def rank(self):return len(self.rows)

def arm(z,axis):
    for q in np.eye(len(z[axis]),dtype=np.int64):
        x=list(z);x[axis]=q
        yield np.einsum('i,j,k->ijk',*x).reshape(-1)

def tangent(z):
    for axis in range(3):yield from arm(z,axis)

def quotient_vector(v,x,p):
    # The quotient by x: choose a nonzero coordinate j, eliminate it, delete it.
    j=next(i for i,a in enumerate(x) if a)
    return np.delete((v-v[j]*pow(int(x[j]),-1,p)*x)%p,j)

def slice_vectors(z,axis,shape):
    other=[i for i in range(3) if i!=axis]
    for a,b in product(range(shape[other[0]]),range(shape[other[1]])):
        w=list(z);w[other[0]]=np.eye(shape[other[0]],dtype=np.int64)[a];w[other[1]]=np.eye(shape[other[1]],dtype=np.int64)[b]
        yield np.einsum('i,j,k->ijk',*w).reshape(-1)

def quotient_checks():
    total=positive=saturated=0
    for p in (10007,10009):
      rng=np.random.default_rng(p+61206)
      for sh in [(3,3,3),(3,5,5),(4,4,4),(4,5,7),(5,5,5),(5,6,7),(5,8,9)]:
        r=(prod(sh)+sum(sh)-3)//(sum(sh)-2)
        for t in sorted({max(sh),max(max(sh),r-1),r}):
          Z=[tuple(rng.integers(1,p,size=n,dtype=np.int64) for n in sh) for _ in range(t)]
          W=Basis(prod(sh),p);W.extend(v for z in Z for v in tangent(z));delta=prod(sh)-W.rank()
          for axis in range(3):
            Q=Basis(prod(sh),p);Q.extend(W.rows);Q.extend(slice_vectors(Z[0],axis,sh));delta2=prod(sh)-Q.rank()
            small=list(sh);small[axis]-=1
            M=Basis(prod(small),p)
            for j,z in enumerate(Z):
                w=list(z);w[axis]=quotient_vector(z[axis],Z[0][axis],p)
                M.extend(arm(w,axis) if j==0 else tangent(w))
            assert delta2==prod(small)-M.rank()
            # Two different marked stars give exactly the same slice image.
            for n in range(3):
              if n==axis:continue
              other=3-n-axis
              S=Basis(prod(sh),p);S.extend(W.rows);num=0;gains=[]
              for j in range(1,t):
                w=list(Z[0]);w[other]=Z[j][other]
                g=S.extend(arm(w,n));gains.append(g);num+=g>0
                assert g<=sh[n]-2
              assert S.rank()==Q.rank()
              assert delta-delta2<=num*(sh[n]-2)
            total+=1;positive+=delta>delta2;saturated+=delta>0 and delta2==0
    print('PASS marked quotient / two literal stars',total,'positive slice gains',positive,'positive corank eliminated by slice',saturated,flush=True)

def add3(a,b):
    x,y=a;u,v=b
    return ((x&~(u|v))|(u&~(x|y))|(y&v), (y&~(u|v))|(v&~(x|y))|(x&u))

def rank_bits(rows,p):
    basis={}
    for row in rows:
      if p==2:
        x=row[0]
        while x:
          i=x.bit_length()-1
          if i not in basis:basis[i]=x;break
          x^=basis[i]
      else:
        x,y=row
        while x|y:
          i=(x|y).bit_length()-1
          if i not in basis:
            basis[i]=(x,y) if (x>>i)&1 else (y,x);break
          b=basis[i]
          x,y=add3((x,y),b[::-1] if (x>>i)&1 else b)
    return len(basis)

def bitrows(sh,t,p,seed):
    rng=random.Random(seed)
    a,b,c=sh
    for _ in range(t):
      Z=[]
      for n in sh:
        z=[rng.randrange(p) for _ in range(n)]
        while not any(z):z=[rng.randrange(p) for _ in range(n)]
        Z.append(z)
      for axis in range(3):
        other=[i for i in range(3) if i!=axis]
        for k in range(sh[axis]):
          x=y=0
          for i,j in product(range(sh[other[0]]),range(sh[other[1]])):
            v=Z[other[0]][i]*Z[other[1]][j]%p
            if not v:continue
            pos=[0]*3;pos[axis]=k;pos[other[0]]=i;pos[other[1]]=j
            off=(pos[0]*b+pos[1])*c+pos[2]
            if v==1:x|=1<<off
            else:y|=1<<off
          yield x,y

def witness_checks():
    for p in (2,3):
      for sh,t in [((3,3,3),4),((3,4,5),6),((4,5,6),9)]:
        R=list(bitrows(sh,t,p,61206));B=Basis(prod(sh),p)
        B.extend([((x>>i)&1)+2*((y>>i)&1) for i in range(prod(sh))] for x,y in R)
        assert rank_bits(R,p)==B.rank()
    print('PASS bit-plane rank vs independent modular elimination: 6 checks',flush=True)
    for sh in [(5,7,8),(5,7,12),(5,9,17),(9,12,35)]:
      N=prod(sh);r=(N+sum(sh)-3)//(sum(sh)-2);ok=False
      for p in (2,3):
        for seed in (61206,61207,61208):
          rank=rank_bits(bitrows(sh,r,p,seed),p)
          print('WITNESS',sh,'r',r,'p',p,'seed',seed,'rank',rank,'ambient',N,flush=True)
          if rank==N:ok=True;break
        if ok:break
      assert ok,sh
    print('PASS four independent full-tangent certificates',flush=True)

def arithmetic_checks():
    cases=0
    for a in range(5,31):
      for b in range(a,41):
        for c in range(b,min(100,(a-1)*(b-1))+1):
          r=(a*b*c+a+b+c-3)//(a+b+c-2)
          for axis in (0,1):
            sh=[a,b,c];sh[axis]-=1;u,v,w=sorted(sh)
            q=min(w,u*v) if w>(u-1)*(v-1) else (u*v*w+u+v+w-3)//(u+v+w-2)
            assert r-1>=q
          cases+=1
    print('PASS nonlargest-axis decrement arithmetic',cases,flush=True)

if __name__=='__main__':
    arithmetic_checks();quotient_checks();witness_checks()
