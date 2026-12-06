import numpy as np
from itertools import product
from collections import Counter

def basis(n,i):
    x=np.zeros(n,dtype=np.int64);x[i]=1;return x

def kron3(a,b,c):return np.einsum('i,j,k->ijk',a,b,c).reshape(-1)

def full_columns(x,y,z):
    u,v,w=len(x),len(y),len(z)
    return [kron3(basis(u,i),y,z) for i in range(u)]+[kron3(x,basis(v,j),z) for j in range(v)]+[kron3(x,y,basis(w,k)) for k in range(w)]

def pure_columns(x,y):return [kron3(x,y,basis(2,k)) for k in range(2)]

class Rank:
    def __init__(self,n,p): self.n=n;self.p=p;self.rows=[];self.piv=[]
    def add(self,columns):
        # exact modular row elimination with normalized pivots
        A=np.asarray(columns,dtype=np.int64).copy()%self.p
        if A.size==0:return
        for j,b in zip(self.piv,self.rows):
            if not len(A):return
            coeff=A[:,j];A=(A-coeff[:,None]*b[None,:])%self.p
        while len(A):
            nonzero=np.flatnonzero(np.any(A,axis=1))
            if not len(nonzero):break
            idx=int(nonzero[0]);b=A[idx].copy();j=int(np.flatnonzero(b)[0]);b=b*pow(int(b[j]),-1,self.p)%self.p
            self.rows.append(b);self.piv.append(j)
            A=np.delete(A,idx,axis=0)
            if len(A):A=(A-A[:,j,None]*b[None,:])%self.p
    @property
    def rank(self):return len(self.rows)

def expected(u,v,L,p):
    assert 2<=L and u<=v
    if L<=u:return max(0,2*u*v-L*(u+v)-2*p)
    a=max(0,2*u-L);b=max(0,v-L)
    return max(0,a*b-(1 if a==1 else 2)*p)

def strip(u,v,rows,cols):
    # rows carry distinct eigenvalues, each entry 1D. Pairs gain 2.
    # Return probes and possibly a single leftover cell.
    a=len(rows);w=len(cols);out=[]
    if not a or not w:return out,None
    if a==1:return [(basis(u,rows[0]),basis(v,j)) for j in cols],None
    def rowpair(i,j,k):out.append((basis(u,i)+basis(u,j),basis(v,k)))
    if a%2==0:
        for k in cols:
            for i,j in zip(rows[::2],rows[1::2]):rowpair(i,j,k)
        return out,None
    for c,d in zip(cols[::2],cols[1::2]):
        for k in (c,d):
            for i,j in zip(rows[:-3:2],rows[1:-3:2]):rowpair(i,j,k)
        i,j,k=rows[-3:]
        rowpair(i,j,c);rowpair(j,k,d)
        out.append((basis(u,i)+basis(u,k),basis(v,c)+basis(v,d)))
    if w%2:
        c=cols[-1]
        for i,j in zip(rows[:-1:2],rows[1:-1:2]):rowpair(i,j,c)
        return out,(rows[-1],c)
    return out,None

def witness(u,v,L):
    anchors=min(u,L);full=[(basis(u,i),basis(v,i),np.array([1,i+2])) for i in range(anchors)]
    if L>u:
        b=min(L-u,u,v-u)
        for j in range(b):full.append((basis(u,j),basis(v,u+j),np.array([1,u+j+2])))
        # extra points after saturation do not change full rank
        while len(full)<L:full.append((basis(u,0),basis(v,0),np.array([1,1])))
        a=max(0,2*u-L);w=max(0,v-L)
        if not a or not w:return full,[]
        out,last=strip(u,v,list(range(u-a,u)),list(range(v-w,v)))
        if last:out.append((basis(u,last[0]),basis(v,last[1])))
        return full,out
    out=[(basis(u,i),basis(v,j)) for i in range(L,u) for j in range(L,v)]
    p,last1=strip(u,v,list(range(L)),list(range(L,v)));out+=p
    # transpose the other strip; choose distinct remaining anchor for odd L.
    labels=list(range(L));labels[-1],labels[-2]=labels[-2],labels[-1]
    p,last2=strip(v,u,labels,list(range(L,u)));out += [(y,x) for x,y in p]
    if last1 and last2:
        i,b=last1;j,a=last2
        assert i!=j
        out.append((basis(u,i)+basis(u,a),basis(v,b)+basis(v,j)))
    elif last1:out.append((basis(u,last1[0]),basis(v,last1[1])))
    elif last2:out.append((basis(u,last2[1]),basis(v,last2[0])))
    return full,out

def local_check(p):
    C=Counter();rng=np.random.default_rng(20261206+p)
    for u in range(2,9):
      for v in range(u,11):
        for L in range(2,min(2*u+1,v+1)+1):
          full,pures=witness(u,v,L);R=Rank(2*u*v,p)
          R.add([c for x,y,z in full for c in full_columns(x,y,z)])
          assert 2*u*v-R.rank==expected(u,v,L,0),(u,v,L,p,2*u*v-R.rank,expected(u,v,L,0))
          for s,(x,y) in enumerate(pures,1):
            R.add(pure_columns(x,y));assert 2*u*v-R.rank==expected(u,v,L,s),(u,v,L,s,p,2*u*v-R.rank,expected(u,v,L,s))
            C['explicit_prefixes']+=1
          assert R.rank==2*u*v
          C['explicit_formats']+=1
          if L>u:C['dependent_full_formats']+=1
          if L==2*u-1 and v>L:C['one_row_exception_formats']+=1
          if (u+v+L)%5==0:
            s=min(max(0,u*v-L),max(0,expected(u,v,L,0)//3))
            A=Rank(2*u*v,p)
            A.add([c for _ in range(L) for c in full_columns(rng.integers(1,p,u),rng.integers(1,p,v),rng.integers(1,p,2))])
            A.add([c for _ in range(s) for c in pure_columns(rng.integers(1,p,u),rng.integers(1,p,v))])
            assert 2*u*v-A.rank==expected(u,v,L,s),(u,v,L,s,p,2*u*v-A.rank,expected(u,v,L,s))
            C['random_actual']+=1
    print('GF',p,dict(C),flush=True)

def global_check(p):
    rng=np.random.default_rng(13579+p)
    for u,s in [(5,2),(5,7),(7,3),(9,4)]:
        v=u+2*s;n=2*s+2;r=u*(s+1)
        R=Rank(u*v*n,p)
        for j in range(r):
            x=rng.integers(1,p,u);y=rng.integers(1,p,v);z=np.zeros(n,dtype=np.int64)
            k=j//u;z[2*k:2*k+2]=rng.integers(1,p,2)
            R.add(full_columns(x,y,z))
        assert R.rank==u*v*n,(u,v,n,r,p,R.rank)
        print('literal original',p,(u,v,n),r,R.rank,flush=True)

if __name__=='__main__':
    for p in (1009,1013):local_check(p);global_check(p)
