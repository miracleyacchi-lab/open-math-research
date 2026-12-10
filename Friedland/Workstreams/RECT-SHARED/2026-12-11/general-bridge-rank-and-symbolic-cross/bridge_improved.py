# Exact arithmetic comparison, same selected gates as executed container code.
from functools import lru_cache
from collections import Counter
def ceil(a,b):return (a+b-1)//b
def pack(u,p,v,q,H):
    if not min(u,p,v,q):return 0
    h,t=divmod(min(p,H*u),u)
    return (u-t)*min(v,h*q)+t*min(v,(h+1)*q)
def bal(n,k):
    d,e=divmod(n,k);return [(d,k-e),(d+1,e)]
def balcost(n,k,m,l):return sum(max(0,s-t)*i*j for s,i in bal(n,k) for t,j in bal(m,l))
@lru_cache(None)
def bridge(u,p,v,q,H):
    if not min(u,p,v,q):return 0
    z=max(pack(u,p,v,q,H),pack(q,v,p,u,H))
    if z==min(u*v,p*q):return z
    k=H*u-p;n=H*q-v
    if 0<=k<u and 0<=n<q:z=max(z,p*q-u*n+bridge(k,u,q,n,H))
    return z
@lru_cache(None)
def lower(u,p,v,q,H):
    if not min(u,p,v,q) or H<=0:return 0
    bound=min(u*v,p*q,H*u*q,H*p*v)
    z=max(pack(u,p,v,q,H),pack(q,v,p,u,H),min(u,p)*min(v,q))
    if z==bound:return z
    if p<u and v<q:return lower(p,u,q,v,H)
    if p>=u and v>=q:
        if H>=2 and u<p<=2*u and q<v<=2*q:z=max(z,u*v-balcost(u,p-u,q,v-q))
        if z==bound:return z
        for h in range(1,min(H-1,p//u,v//q)+1):
            z=max(z,h*u*q+lower(u,p-h*u,v-h*q,q,H-h))
            if z==bound:return z
        k=H*u-p;n=H*q-v
        if k>=0 and n>=0 and k+n<p+v:z=max(z,p*q-u*n+lower(k,u,q,n,H))
        k=H*q-v;n=H*u-p
        if k>=0 and n>=0 and k+n<p+v:z=max(z,v*u-q*n+lower(k,q,u,n,H))
    return min(z,bound)
def gates(b,c):
    r=ceil(3*b*c,b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    H=ceil(v,q);H0=ceil(p,u)
    base=u*v<=r
    oldind=(H0+2)*u<=r and u*v-pack(u,p,v,q,H0)<=r
    oldcoupled=(H+2)*u<=r and u*v-bridge(u,p,v,q,H)<=r
    dense=k>0 and l>0 and balcost(u,k,q,l)<=r
    laur=False
    if k>0 and l>0 and u//k==q//l:
        d,h=divmod(u,k);_,j=divmod(q,l);hh=k-h;J=l-j;K=h*J;C=hh*j
        if d>0 or h<=2*hh:
            if h==hh or J==j or (h<=hh and J<=j) or (h>=hh and J>=j):R=min(K,C)
            elif h<hh and J>j:R=K-balcost(h,hh-h,j,J-j)
            else:R=K-balcost(J,j-J,hh,h-hh)
            laur=K-R<=r
    old=base or oldind or oldcoupled or dense or laur or c==b+1
    ok=any((J+2)*u<=r and u*v-lower(u,p,v,q,J)<=r for J in range(1,H+1))
    return old,ok,H,r
if __name__=='__main__':
    C=Counter();miss=Counter();perfect=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            old,ok,H,r=gates(b,c);C['total']+=1;C['old']+=old;C['new']+=ok;C['additional']+=ok and not old;C['union']+=ok or old
            if not (ok or old):miss[H]+=1
            if ok and not old and r*(b+c+1)==3*b*c:perfect.append((b,c,r))
    print(C,miss,perfect)
