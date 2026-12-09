from collections import Counter
from functools import lru_cache
from check import params,gate

def cd(x,y):return -(-x//y)
def pack(u,p,v,q,H):
    if min(u,p,v,q)==0:return 0
    h,t=divmod(min(p,H*u),u)
    return (u-t)*min(v,h*q)+t*min(v,(h+1)*q)
@lru_cache(None)
def bridge(u,p,v,q,H):
    if min(u,p,v,q)==0:return 0
    z=max(pack(u,p,v,q,H),pack(q,v,p,u,H))
    if z==min(u*v,p*q):return z
    k,n=H*u-p,H*q-v
    if 0<=k<u and 0<=n<q:return max(z,p*q-u*n+bridge(k,u,q,n,H))
    return z

def previous(b,c):
    r,p,q,u,v,k,l=params(b,c)
    h,t=divmod(p,u);H=cd(p,u)
    a=(H+2)*u<=r and (u-t)*max(0,v-h*q)+t*max(0,v-(h+1)*q)<=r
    H=cd(v,q);d=(H+2)*u<=r and u*v-bridge(u,p,v,q,H)<=r
    g=gate(b,c)
    return a or d or u*v<=r or (g is not None and g[0]),a,d

def main():
    C=Counter(); failures=[]; additions=[]; d=Counter(); cone=Counter()
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            r,p,q,u,v,k,l=params(b,c);s=c-b;g=gate(b,c);prev,a,br=previous(b,c);now=prev or bool(g and g[1]);perfect=r*(b+c+1)==3*b*c
            assert k>=0 and l>=k and (k==0 or l<=2*k)
            if k:
                assert q>=u
                if g[1] and not g[0]:assert u>k and u<2*k and q<l<2*q
            C.update(total=1,old_global=bool(g and g[0]),new_global=bool(g and g[1]),previous_union=prev,new_union=now,new_total=now and not prev,perfect=perfect,perfect_previous=perfect and prev,perfect_new=perfect and now)
            if now and not prev:additions.append((b,c,r))
            if not now:
                H=cd(v,q); d[('p/u floor',p//u)]+=1;d[('H',H)]+=1;d[('moment_ok',(H+2)*u<=r)]+=1
                if (H+2)*u<=r and p*p+u*u<=H*p*u and v*v+q*q<=H*v*q:cone['would pass with cone theorem']+=1
                if len(failures)<50:failures.append((b,c,r,p,q,u,v,H, (H+2)*u<=r, u*v-bridge(u,p,v,q,H),r*(b+c+1)-3*b*c,perfect))
    print(dict(C)); print('additional examples',additions[:20]); print('failure distribution',d.most_common(40));print('cone',cone);print('first failures',failures)
if __name__=='__main__':main()
