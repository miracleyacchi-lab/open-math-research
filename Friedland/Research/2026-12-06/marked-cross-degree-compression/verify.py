"""Exact modular checks of marked cross-arm ranks and support compression.
No finite-field genericity or complex degree claimed from a sample.
"""
import numpy as np
from itertools import permutations, combinations
from math import gcd

class Basis:
    def __init__(self,n,p): self.n=n; self.p=p; self.rows=[]; self.piv=[]
    def copy(self):
        b=Basis(self.n,self.p); b.rows=self.rows.copy(); b.piv=self.piv.copy(); return b
    def reduce(self,v):
        v=np.array(v,dtype=np.int64)%self.p
        for j,row in zip(self.piv,self.rows):
            if v[j]: v=(v-v[j]*row)%self.p
        return v
    def add(self,v):
        v=self.reduce(v); nz=np.flatnonzero(v)
        if not len(nz): return 0
        j=int(nz[0]); self.rows.append(v*pow(int(v[j]),-1,self.p)%self.p); self.piv.append(j); return 1
    def extend(self,vs): return sum(self.add(v) for v in vs)
    def rank(self):return len(self.rows)

def arm(x,y,z,n,axis=2):
    vs=[x,y,z]; out=[]
    for q in np.eye(n,dtype=np.int64):
        w=vs.copy();w[axis]=q
        out.append(np.einsum('i,j,k->ijk',*w).reshape(-1))
    return out

def calc(sh,t,p,rng):
    a,b,c=sh;N=a*b*c;s=a+b+c-2
    Z=[tuple(rng.integers(0,p,size=n,dtype=np.int64) for n in sh) for _ in range(t)]
    W=Basis(N,p)
    for z in Z:
        for i,n in enumerate(sh):W.extend(arm(*z,n,i))
    delta=N-W.rank()
    if not delta:return None
    fr=[i for i in range(N) if i not in W.piv];assert len(fr)==delta
    E={}
    for i,j in permutations(range(t),2):
        E[i,j]=[W.reduce(v)[fr] for v in arm(Z[i][0],Z[j][1],Z[0][2],c)]
        assert Basis(delta,p).extend(E[i,j])<=c-2
    # Full span, using nested bases of old factors; generic samples have full bases.
    B=Basis(delta,p); J=list(range(max(a,b))); I=list(range(a)); K=list(range(b))
    pos=[]
    for i in I:
        for j in K:
            if i!=j:
                g=B.extend(E[i,j]);
                if g:pos.append((i,j,g))
    assert B.rank()==delta
    # Empirical exact saturation counts of all stars for multiple orders.
    # The computed Dstar is not a Pluecker degree.  On each sampled configuration
    # explicitly check the saturation condition for the chosen anchors before compression.
    Dstar=0
    for i in range(t):
        for incoming in [False,True]:
            gains=[]
            for rep in range(2):
                js=[j for j in range(t) if j!=i];rng.shuffle(js)
                B=Basis(delta,p);g=[B.extend(E[j,i] if incoming else E[i,j]) for j in js]
                gains.append(g)
                assert all(g[k]>=g[k+1] for k in range(len(g)-1)), (sh,t,p,i,g)
            assert gains[0]==gains[1]
            Dstar=max(Dstar,sum(x>0 for x in gains[0]))
    h=min(t,Dstar+1); J=list(range(h))
    for i in range(t):
        for incoming in [False,True]:
            B=Basis(delta,p);B.extend(v for j in J if i!=j for v in (E[j,i] if incoming else E[i,j])); rr=B.rank()
            B.extend(v for j in range(t) if i!=j for v in (E[j,i] if incoming else E[i,j]));assert rr==B.rank()
    B=Basis(delta,p); B.extend(v for i,j in permutations(J,2) for v in E[i,j]);assert B.rank()==delta
    # Compare the new arithmetic degree cap with the previous allowable degrees.
    e=t*s-W.rank()
    u,v=sorted((a,b)); vals=[]
    for D in range(1,a+b-1):
        if (t*D+delta)%c:continue
        if t>max(sh) and D>a+b-2-(e+t-c-1)//(t-c):continue
        ext=(v-u)*min(u,D)
        cap=(c-2)*min(u*v-t,u*D,(u*D+ext)//2,D*(D+1)//2)
        if delta<=cap:vals.append(D)
    assert vals,(sh,t,p,delta,e)
    # Independent degree lower bound from literal positive edge gains in basis construction.
    deg=[0]*t
    for i,j,g in pos:deg[i]+=1;deg[j]+=1
    assert max(deg)<=max(vals), (sh,t,p,delta,deg,vals)
    return delta,Dstar,h,len(pos),min(vals),len(E)

if __name__=='__main__':
    cases=[(3,3,3),(3,5,5),(3,7,7),(3,4,5),(4,4,4),(4,5,6),(5,5,5),(5,5,6),(5,6,7),(5,6,10),(6,6,6),(6,7,8),(7,7,7),(5,8,9)]
    configs=edges=compressed=0
    for p in [10007,10009]:
      rng=np.random.default_rng(p+61206)
      for sh in cases:
        a,b,c=sh; r=(a*b*c+a+b+c-3)//(a+b+c-2)
        for t in sorted({max(sh),max(max(sh),r-1),r}):
          if t>a*b:continue
          z=calc(sh,t,p,rng)
          if z is None:continue
          configs+=1;edges+=z[-1];compressed+=z[2]<t
          print(sh,'p',p,'t',t,'delta, empirical_star_count, anchors, positive_basis_edges, min_admissible_degree, edges',z,flush=True)
    print('PASS',configs,'positive-corank samples;',edges,'ordered cross arms;',compressed,'strict support compressions')
