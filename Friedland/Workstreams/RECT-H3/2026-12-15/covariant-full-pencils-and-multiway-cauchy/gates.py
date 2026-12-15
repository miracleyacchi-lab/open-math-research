import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path[:0]=[str(base/'../h3_g43'),str(base/'../rectangular-diagonal-pools-and-pair-splits')]
from family import fmt,star
from math import ceil

def basic(A,B,C):
    L,s,R,m,q,*_=fmt(A,B,C)
    if not(A%2==0 and A>=6 and B>=5 and L<C<(A-1)*(B-1) and B<=m and 0<q<s):return
    K=2*B-m;k=K-1;M=m+1;j=s-q;D=M-B
    if K<3 or k*(C-M)>2*(R-M):return
    G=M*min(D,K-2)
    Delta=max(0,K*(C-m)-2*(R-m))
    H,e=divmod(Delta,G)
    if not e or j<2:return
    return R,m,q,K,j,H,e,G

def block_ok(K,d,r):
    if K<3 or r<1 or (K*d-r)%2:return False
    if r<d:return True
    if d%2 or d<4 or r%2:return False
    p=(r+d-3)//(d-2)
    return 3*p<=K and K-3*p!=1

def multi(A,B,C,force_v=None):
    v0=basic(A,B,C)
    if not v0:return
    R,m,q,K,j,H,e,G=v0;M=m+1
    for v in (range(2,j+1) if force_v is None else [force_v]):
        if v*H>q or v>j or j*H+(j+v-1)//v>q:continue
        for d in range(3,min(C-m,m//(v-1))+1):
            r=e+(e-K*d)%2
            if not block_ok(K,d,r) or v*r>M:continue
            n=(K*d-r)//2;x=n-(v-1)*m-M
            if x<0 or R-m-v*H*M<n:continue
            return (*v0,v,d,r,x)

def pair_old(A,B,C):
    v=basic(A,B,C)
    if not v:return False
    R,m,q,K,j,H,e,G=v
    if m!=B or C<2*B:return False
    r=(B+1)//2;r-=(r-B)%2
    x=(B*B-r)//2-(2*B+1)
    return 1<=e<=r and j*H+(j+1)//2<=q and R-2*B-(2*H+1)*(B+1)>=x

if __name__=='__main__':
    from collections import Counter
    co=Counter();good={};best=[]
    for A in range(6,122,2):
      for B in range(5,81):
       for C in range(A+B-1,min((A-1)*(B-1),5*A)):
        v=multi(A,B,C)
        if not v:continue
        R,m,q,K,j,H,e,G,w,d,r,x=v;co['all']+=1
        co['rect']+=m>B;co['v>=3']+=w>=3
        if not star(A,B,C) and not pair_old(A,B,C):
          co['outside old']+=1
          key=(w,m>B)
          good[key]=min(good.get(key,(10**100,)),(A*B*C,A,B,C,v))
          co['multimarker']+=r>=d
          if w>=3 or m>B or r>=d:best.append((A*B*C,A,B,C,v))
    print(co,flush=True)
    print('best classes',sorted(good.items()),flush=True)
    print('first',sorted(best)[:30],flush=True)

def tagged(A,B,C,force_v=None):
    v0=basic(A,B,C)
    if not v0:return
    R,m,q,K,j,H,e,G=v0;M=m+1;D=M-B
    for v in range(2,min(j,D)+1) if force_v is None else [force_v]:
        if v>j or j*H+(j+v-1)//v>q:continue
        for d in range(3,C-m+1):
            r=e+(e-K*d)%2
            if not block_ok(K,d,r):continue
            p=1 if r<d else (r+d-3)//(d-2)
            if v*p>D or r+v*p>M:continue
            n=(K*d-r)//2
            if n<M or R-m-H*M<n:continue
            return (*v0,v,d,r,n-M,p)
