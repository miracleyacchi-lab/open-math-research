"""Exact arithmetic lower bound. u*v input, p*q output, s arrows."""
from functools import lru_cache
from collections import Counter

def pack(u,p,v,q,s):
    if min(u,p,v,q,s)<=0:return 0
    e,f=divmod(min(p,s*u),u)
    return (u-f)*min(v,e*q)+f*min(v,(e+1)*q)

def pencil(u,p,v,q,s):
    """Two-arrow balanced pencils, plus independent projected third-arrow blocks."""
    if s<2 or not (0<u<p and 0<q<v):return 0
    k=p-u;l=v-q;d,h=divmod(u,k);e,j=divmod(q,l)
    if d<e:return u*v # injective
    if d>e:return p*q # onto
    H=k-h;J=l-j;K=h*J;C=H*j
    base=u*v-K
    assert base==p*q-C
    if not K or not C:return base
    # One original extra arrow can realize (d+1)^2 independent products
    W=(s-2)*(d+1)**2
    return base+max(pack(h,H,J,j,W),pack(j,J,H,h,W),pack(H,h,j,J,W),pack(J,j,h,H,W),min(h,H)*min(J,j) if W else 0)

@lru_cache(None)
def bound(u,p,v,q,s):
    if min(u,p,v,q,s)<=0:return 0
    cap=min(u*v,p*q,s*u*q,s*p*v)
    z=max(pack(u,p,v,q,s),pack(q,v,p,u,s),min(u,p)*min(v,q))
    if z==cap:return z
    if p<u and v<q:return bound(p,u,q,v,s)
    if p>=u and v>=q:
        z=max(z,pencil(u,p,v,q,s))
        if z==cap:return z
        for h in range(1,min(s-1,p//u,v//q)+1):
            z=max(z,h*u*q+bound(u,p-h*u,v-h*q,q,s-h))
            if z==cap:return z
        k=s*u-p;n=s*q-v
        if k>=0 and n>=0 and k+n<p+v:
            z=max(z,p*q-u*n+bound(k,u,q,n,s))
    assert z<=cap,(u,p,v,q,s,z,cap)
    return z

def gate(b,c):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r
    S=min((v+q-1)//q,r//u-2)
    return any(u*v-bound(u,p,v,q,s)<=r for s in range(1,S+1))

def audit(B):
    counts=Counter();miss=[]
    for b in range(5,B+1):
        for c in range(b+1,2*b-2):
            r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
            g=gate(b,c);counts['all']+=1;counts['new_gate']+=g
            if k>0 and l>0:
                d=u//k;e=q//l;counts['equal_d0']+=d==e==0;counts['d0_covered']+=(d==e==0 and g)
                if d==e==0 and not g:miss.append((b,c,r,u,p,q,v))
    print('audit',B,dict(counts),'d0 misses',len(miss),miss[:20],flush=True)

if __name__=='__main__':
    for b,c in [(245,319),(257,334),(278,362),(288,375),(300,390)]:
        r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r
        k=3*u-p;n=3*q-v
        z=pencil(k,u,q,n,3)
        print((b,c,r),'reflected',k,u,q,n,'rank',z,'/',u*n,'original',bound(u,p,v,q,3),'/',p*q, 'gate',gate(b,c))
        assert z==u*n and gate(b,c)
    audit(300)
