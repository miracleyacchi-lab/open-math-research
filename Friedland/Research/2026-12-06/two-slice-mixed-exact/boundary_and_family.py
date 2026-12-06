import numpy as np
from verify import Rank,full_columns,pure_columns
from global_verify import rankmod
from bounds import c2,best_axis
from collections import Counter

def boundary(p):
    rng=np.random.default_rng(723+p);C=Counter()
    for u in range(2,7):
      for v in range(u,9):
       for L in (0,1):
        for r in range(max(L,1),u*v+1,2):
          R=Rank(2*u*v,p)
          if L:R.add(full_columns(rng.integers(1,p,u),rng.integers(1,p,v),rng.integers(1,p,2)))
          R.add([c for _ in range(r-L) for c in pure_columns(rng.integers(1,p,u),rng.integers(1,p,v))])
          assert 2*u*v-R.rank==c2(u,v,r,L),(p,u,v,L,r,2*u*v-R.rank,c2(u,v,r,L))
          C['boundary_actual']+=1
    print('GF',p,dict(C),flush=True)

def literal_odd(p):
    for a,b in [(5,7),(7,13)]:
      u=a;v=a+b-2;n=b;r=(a*b+1)//2
      rng=np.random.default_rng(27893+p+a+b);A=[]
      counts=[a]*(b//2)+[(a+1)//2]
      assert sum(counts)==r
      for k,L in enumerate(counts):
        for _ in range(L):
          x=rng.integers(1,p,u);y=rng.integers(1,p,v);z=np.zeros(n,dtype=np.int64)
          z[2*k:min(n,2*k+2)]=rng.integers(1,p,min(2,n-2*k))
          A.extend(full_columns(x,y,z))
      rank=rankmod(np.asarray(A,dtype=np.int64)%p,p)
      assert rank==u*v*n,(p,a,b,rank)
      print('odd-family original',p,(a,b,v),r,rank,flush=True)

def family():
    C=Counter()
    for a in range(3,101):
      for b in range(a,201):
        c=a+b-2;r=(a*b+1)//2
        if a*b%2==0:
          n=a if a%2==0 else b;u=b if a%2==0 else a
          assert best_axis(u,c,n,r)==0;C['even_product']+=1
        elif 2*b>=a*a-4*a+5:
          assert best_axis(a,c,b,r)==0;C['odd_sufficient']+=1
    print(dict(C))
if __name__=='__main__':
    family()
    for p in (1009,1013):boundary(p);literal_odd(p)
