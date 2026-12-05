import numpy as np
from math import gcd, ceil
from itertools import product

class Basis:
    def __init__(self,n,p): self.n=n;self.p=p;self.rows=[];self.piv=[]
    def copy(self):
        b=Basis(self.n,self.p);b.rows=self.rows.copy();b.piv=self.piv.copy();return b
    def add(self,v):
        p=self.p;v=np.array(v,dtype=np.int64)%p
        for j,row in zip(self.piv,self.rows):
            if v[j]: v=(v-v[j]*row)%p
        nz=np.flatnonzero(v)
        if nz.size:
            j=int(nz[0]);v=v*pow(int(v[j]),-1,p)%p;self.piv.append(j);self.rows.append(v);return 1
        return 0
    def rank(self):return len(self.rows)

def cd(a,b):return (a+b-1)//b

def dmin(m,e,d,n):
    return next((z for z in range(1,n//gcd(m,n)+1) if (m*(d-n-z)-e)%n==0),None)

def arms(z,shape,p):
    out=[]
    for i,n in enumerate(shape):
        g=[]
        for j in range(n):
            t=list(z); t[i]=np.eye(n,dtype=np.int64)[j]
            g.append(np.einsum('i,j,k->ijk',*t).reshape(-1)%p)
        out.append(g)
    return out

formats=[(3,3,3),(3,3,5),(3,5,5),(3,7,7),(3,4,5),(4,4,4),(4,5,6),(5,5,5),(5,5,6),(5,6,7),(5,6,10),(6,6,6),(6,7,8),(7,7,7),(5,8,9)]
checks=0;positive=0;prefix=0;armchains=0
for p in [10007,10009]:
  rng=np.random.default_rng(p+61206)
  for shape in formats:
    a,b,c=shape;N=a*b*c;d=a+b+c-2;r=cd(N,d);B=Basis(N,p)
    # same actual factors for all pure and full stages
    z=[tuple(rng.integers(0,p,size=n,dtype=np.int64) for n in shape) for _ in range(r+3)]
    for m in range(1,r+1):
      prev=B.rank(); ep=(m-1)*d-prev; gs=arms(z[m-1],shape,p)
      lam=[]
      for i,n in enumerate(shape):
        T=B.copy();v=sum(T.add(t) for t in gs[i]);lam.append(v)
        assert v%gcd(m-1,n)==0,(shape,p,m,i,v)
        # two further pure probes: same old full points, new independent pairs
        if m>=c and m in (c,r):
          last=v
          for jj in [r,r+1]:
            v2=sum(T.add(t) for t in arms(z[jj],shape,p)[i]);assert v2%gcd(m-1,n)==0 and v2<=last
            last=v2;armchains+=1
        checks+=1
      for g in gs:
        for t in g:B.add(t)
      q=B.rank()-prev;mu=d-q;e=m*d-B.rank();delta=N-B.rank()
      assert sum(lam)>=q+2 or q==0 or prev==N,(shape,m,q,lam) # when radial already contained this may not apply; generic prev<N
      if m>c and delta>0:
        positive+=1
        for i,n in enumerate(shape):
          v=lam[i];dl=dmin(m,e,d,n);K=N//n-(m-1)
          assert dl is not None and max(1,n-mu,cd(delta+q,K))<=v<=min(n,q-dl)
          D=ep+n-v;j=m-1-n
          if j==0:assert D==0
          else:
            dp=dmin(m-1,D,d,n)
            assert dp is not None and dp<=d-n-cd(D,j)
          prefix+=1
    print('format',shape,'p',p,'r',r,'rank',B.rank(),'/',N,flush=True)
print('PASS pure_gain_checks',checks,'positive_prefixes',positive,'mixed_degree_checks',prefix,'additional_pure_gain_checks',armchains)
