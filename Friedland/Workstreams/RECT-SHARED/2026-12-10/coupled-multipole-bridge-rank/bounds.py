from functools import lru_cache

def pack(u,p,v,q,H):
    if not min(u,p,v,q,H): return 0
    h,t=divmod(min(p,H*u),u)
    return (u-t)*min(v,h*q)+t*min(v,(h+1)*q)
@lru_cache(maxsize=None)
def bound(u,p,v,q,H):
    if not min(u,p,v,q,H):return 0
    B=min(u*v,p*q)
    z=max(pack(u,p,v,q,H),pack(q,v,p,u,H))
    # use two-channel explicit shifted diagonal blocks, optional direct decomposition
    if z==B:return z
    k=H*u-p;n=H*q-v
    if 0<=k<u and 0<=n<q:
        y=p*q-u*n+bound(k,u,q,n,H)
        z=max(z,y)
    assert 0<=z<=B,(u,p,v,q,H,z,B)
    return z

def gates(b,c):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;h,t=divmod(p,u);H=h+bool(t);de=(u-t)*max(0,v-h*q)+t*max(0,v-(h+1)*q)
    old=(H+2)*u<=r and de<=r
    H=(v+q-1)//q
    # choose max with direct conic
    new=uv_conic=(u*v<=r)
    z=None
    if (H+2)*u<=r:
        z=bound(u,p,v,q,H)
        new |= u*v-z<=r
    return old,new,(b,c,r,p,q,u,v,H,z, u*v-r)
if __name__=='__main__':
    from collections import Counter
    C=Counter();ex=[];perfect=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            a,n,data=gates(b,c); C[a,n]+=1
            if n and not a:
                if len(ex)<30:ex.append(data)
                if data[2]*(b+c+1)==3*b*c and len(perfect)<30:perfect.append(data)
    print(C);print(ex);print('perfect',perfect)
