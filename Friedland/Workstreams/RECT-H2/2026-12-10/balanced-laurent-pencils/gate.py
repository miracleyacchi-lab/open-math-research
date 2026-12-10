"""Integer sufficient rank bound from balanced two-arrow shift pencils."""
def params(b,c):
    r=(3*b*c+b+c)//(b+c+1);p=r-b;q=r-c;u=2*b-r;v=2*c-r;k=p-u;l=v-q
    return r,p,q,u,v,k,l

def types(n,g):
    a,t=divmod(n,g)
    return [(a,g-t)]+([(a+1,t)] if t else [])

def rank_bound(h,H,J,j):
    if min(h,H,J,j)==0:return 0
    if h<=H and J<=j or h>=H and J>=j or h==H or J==j:
        return min(h*J,H*j)
    if h>H: h,H,J,j=J,j,h,H
    assert h<H and J>j
    K=sum(a*b*max(0,s-t) for s,a in types(h,H-h) for t,b in types(j,J-j))
    return h*J-K

def gate(b,c):
    r,p,q,u,v,k,l=params(b,c)
    if min(k,l)<=0:return None
    d,h=divmod(u,k);e,j=divmod(q,l)
    if d!=e:return None
    H=k-h;J=l-j;K=h*J;C=H*j
    if d==0 and h>2*H:return None
    R=rank_bound(h,H,J,j)
    assert 0<=R<=min(K,C)
    return K-R<=r,(d,h,H,j,J,K,C,R)
