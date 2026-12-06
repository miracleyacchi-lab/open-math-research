from collections import Counter
from itertools import product
from math import gcd,lcm
import numpy as np


def packed(p,A,B,q):
    if p==0 or A==0 or B==0:return 0
    x,y=min(q,A),min(q,B)
    if p==1:return x*y
    if p==2:return 2*x*y-max(0,2*x-A)*max(0,2*y-B)
    sizes=lambda a:[q]*(a//q)+([a%q] if a%q else [])
    return sum(sorted((a*b for a in sizes(A) for b in sizes(B)),reverse=True)[:p])

def caprow(n,u,v,q,t,p,k):
    A,B=max(0,u-q-k),max(0,v-q-k)
    return max(0,A*B-packed(p,A,B,q)-q*(n-1-p)-(t-k))

def matching(p):
    n=len(p);slots=[h for h,c in enumerate(p) for _ in range(c)]
    assert len(slots)==n and max(p)<=n-1
    dest=[-1]*n
    def add(i,seen):
        for j,h in enumerate(slots):
            if i==h or j in seen:continue
            seen.add(j)
            if dest[j]<0 or add(dest[j],seen):dest[j]=i;return True
        return False
    for i in range(n):assert add(i,set())
    f=[-1]*n
    for j,i in enumerate(dest):f[i]=slots[j]
    assert all(i!=h for i,h in enumerate(f)) and [f.count(h) for h in range(n)]==list(p)
    return f

def rank(A,p):
    A=np.array(A,dtype=np.int64).copy()%p
    m,n=A.shape;k=0
    for j in range(n):
        idx=np.flatnonzero(A[k:,j])
        if not len(idx):continue
        i=k+int(idx[0]);A[[k,i]]=A[[i,k]]
        A[k]=A[k]*pow(int(A[k,j]),-1,p)%p
        if k+1<m:A[k+1:]=(A[k+1:]-A[k+1:,j,None]*A[k])%p
        k+=1
        if k==m:break
    return k

def kron(a,b):return np.outer(a,b).ravel()

def mat_case(n,u,v,q,t,p,k,prime,rng):
    U,V=u-q,v-q;f=matching(p)
    b=rng.integers(0,prime,(q,n,U));c=rng.integers(0,prime,(q,n,V));y=rng.integers(0,prime,(t,U));z=rng.integers(0,prime,(t,V))
    marked=[h for h,count in enumerate(k) for _ in range(count)]
    rad=[kron(ya,za) for ya,za in zip(y,z)]
    eyeU=np.eye(U,dtype=np.int64);eyeV=np.eye(V,dtype=np.int64)
    # Explicit row columns after regularization, no independent replacement factors.
    corank=0;exact=0
    for h in range(n):
        cols=rad.copy()
        for i in range(n):
            if i==h:continue
            for j in range(q):cols.append(kron(b[j,i]-b[j,h],c[j,i]-c[j,h]))
            if f[i]==h:
                for j in range(q):
                    for l in range(q):
                        if j!=l:cols.append(kron(b[j,i]-b[j,h],c[l,i]-c[l,h]))
        for alpha,ha in enumerate(marked):
            if h==ha:
                cols.extend(kron(ee,z[alpha]) for ee in eyeU)
                cols.extend(kron(y[alpha],ee) for ee in eyeV)
        d=U*V-rank(np.array(cols).reshape(-1,U*V),prime)
        pred=caprow(n,u,v,q,t,p[h],k[h])
        assert d<=pred,(n,u,v,q,t,p,k,prime,h,d,pred)
        if p[h]<=2:assert d==pred;exact+=1
        corank+=d
    return corank,exact


def previous(n,u,v,q,t):
    d=caprow(n,u,v,q,t,1,0)
    if not t or not d:return n*d
    e=caprow(n,u,v,q,t,1,1);U=u-q;V=v-q
    w=max(0,min(q+1,U)*min(q+1,V)-min(q,U)*min(q,V)-1)
    kap=max(0,(U-1)*(V-1)-min(q+1,U-1)*min(q+1,V-1)-q*(n-2)-t+2) if t>=2 else e
    P=n//2 if n%2==0 else (n-3)//2
    return min(n*d-t*(d-e)-i*min(d,w)-2*min(P-i,(t-i)//2)*(e-kap) for i in range(min(t,n-t,P)+1))

def swap(n,u,v,q,t):
    d=caprow(n,u,v,q,t,1,0)
    if not t or not d:return n*d
    e=caprow(n,u,v,q,t,1,1)
    gain=d+e-min(caprow(n,u,v,q,t,0,1)+caprow(n,u,v,q,t,2,0),caprow(n,u,v,q,t,0,0)+caprow(n,u,v,q,t,2,1))
    return (n-t)*d+t*e-min(t,n-t)*max(0,gain)

if __name__=='__main__':
    C=Counter();newzero=[]
    for a in range(3,19):
      for b in range(a,26):
        for c in range(b,min(60,(a-1)*(b-1))+1):
          if a==3 and b==c and b%2:continue
          r=(a*b*c+a+b+c-3)//(a+b+c-2);G=lcm(gcd(a,r),gcd(b,r),gcd(c,r));old=[];new=[]
          for n,u,v in [(a,b,c),(b,a,c),(c,a,b)]:
            q,t=divmod(r,n);old.append(previous(n,u,v,q,t));new.append(swap(n,u,v,q,t))
          x=min(old)//G*G;y=min(x,min(new)//G*G)
          C['formats']+=1;C['old_zero']+=x==0;C['new_zero']+=y==0;C['old_sum']+=x;C['new_sum']+=y;C['improved']+=y<x
          if x>0 and y==0:newzero.append((a,b,c,r,x,y))
    print('comparison:',dict(C));print('additional zero caps:',newzero)
    rng=np.random.default_rng(2026120612)
    cases=[]
    for j in range(180):
        n=int(rng.integers(3,11));u=int(rng.integers(3,12));v=int(rng.integers(3,14));q=int(rng.integers(1,min(u,v)));t=int(rng.integers(0,n))
        f=[int(rng.choice([h for h in range(n) if h!=i])) for i in range(n)]
        p=[f.count(h) for h in range(n)]
        if j%3==0:ks=[0]*n;ks[int(rng.integers(0,n))]=t
        else:ks=list(np.bincount(rng.integers(0,n,t),minlength=n))
        cases.append((n,u,v,q,t,p,ks))
    for prime in [10007,10009]:
        cnt=Counter()
        for case in cases:
            d,ex=mat_case(*case,prime,rng)
            cnt['cases']+=1;cnt['rows']+=case[0];cnt['exact_p_le_2_rows']+=ex;cnt['p_ge_3_rows']+=case[0]-ex
            cnt['full_regularized_cases']+=d==0;cnt['strict_packing_gain_cases']+=d<sum(caprow(*case[:5],p,k) for p,k in zip(case[5],case[6]))
        print('GF',prime,dict(cnt))

# Literal original tangent matrices for a fixed independent set of small cases.
def literal_case(n,u,v,q,t,p,k,prime,rng):
    U,V=u-q,v-q;f=matching(p)
    b=rng.integers(0,prime,(q,n,U));c=rng.integers(0,prime,(q,n,V));y=rng.integers(0,prime,(t,U));z=rng.integers(0,prime,(t,V))
    E=[np.eye(dim,dtype=np.int64) for dim in (n,u,v)]
    P=np.zeros((n,n),dtype=np.int64)
    P[f,np.arange(n)]=1
    mats=[(E[0]+2*(j+1)*P)%prime for j in range(q)]
    if any(rank(M,prime)<n for M in mats):
        return None
    marks=[]
    for j in range(q):
        for i in range(n):
            marks.append((mats[j][:,i],np.r_[E[1][j,:q],b[j,i]],np.r_[E[2][j,:q],c[j,i]]))
    marked=[h for h,count in enumerate(k) for _ in range(count)]
    for a,h in enumerate(marked):marks.append((E[0][h],np.r_[np.zeros(q,dtype=np.int64),y[a]],np.r_[np.zeros(q,dtype=np.int64),z[a]]))
    cols=[]
    tri=lambda a,b,c:(a[:,None,None]*b[None,:,None]*c[None,None,:]).ravel()%prime
    for a,b,c in marks:
        cols.extend(tri(x,b,c) for x in E[0]);cols.extend(tri(a,x,c) for x in E[1]);cols.extend(tri(a,b,x) for x in E[2])
    corank=n*u*v-rank(np.array(cols),prime)
    cap=sum(caprow(n,u,v,q,t,ph,kh) for ph,kh in zip(p,k))
    return corank,cap

if __name__=='__main__':
    rng=np.random.default_rng(2026120613)
    cases=[]
    for j in range(30):
        n=int(rng.integers(3,7));u=int(rng.integers(3,8));v=int(rng.integers(3,9));q=int(rng.integers(1,min(u,v,4)));t=int(rng.integers(0,n))
        f=[int(rng.choice([h for h in range(n) if h!=i])) for i in range(n)]
        p=[f.count(h) for h in range(n)];k=list(np.bincount(rng.integers(0,n,t),minlength=n))
        cases.append((n,u,v,q,t,p,k))
    for prime in [10007,10009]:
        cnt=Counter()
        for case in cases:
            v=literal_case(*case,prime,rng)
            if v is None:cnt['singular_basis_skips']+=1;continue
            cnt['literal_cases']+=1;corank,cap=v
            cnt['bound_met']+=corank<=cap;cnt['full']+=corank==0
            if corank>cap: print('literal specialization below generic lower bound:',case,prime,v)
        print('literal GF',prime,dict(cnt))
