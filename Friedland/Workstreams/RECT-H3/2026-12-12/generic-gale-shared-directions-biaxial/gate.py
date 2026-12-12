from functools import lru_cache
def ceildiv(a,b):return -(-a//b)
def gain(d,c,s):return max(0,d-1-ceildiv(s,c-1))
@lru_cache(None)
def options(d,c,m,s,q,h,k):
    J=min(h,d+c-4-s,d+c-8);out={}
    for ell in range(2,min(k,m//q)+1):
        dp={(0,0):0}
        for j in range(1,J+1):
            for i in range(max(0,j-(c-4)),min(j,d-4)+1):
                l=j-i;a,z=d-i,c-l
                opt=[]
                if i:opt.append(dp[i-1,l]+min(ell,gain(z,a,s)))
                if l:opt.append(dp[i,l-1]+min(ell,gain(a,z,s)))
                G=max(opt);dp[i,l]=G;m0=a*z-(a+z-2+s)
                t=min(ell,G//(s-h+j),m0-ell*q)
                if t>0:out[ell]=max(out.get(ell,0),t)
    return out
@lru_cache(None)
def local(d,b,c,m):
    D=d*c-m;L=d+c-2;s=D-L;k=m-b
    if min(d,c)<4 or not 1<=s<=L-2 or k<=0:return False
    q,h=divmod(D,s);e=m-k*q
    if e<=0:return True
    if e*s>k*h:return False
    cap=options(d,c,m,s,q,h,k);f=[0]*(k+1)
    for i in range(1,k+1):
        f[i]=max([f[i-1]]+[f[i-l]+t for l,t in cap.items() if l<=i])
    return f[k]>=e
def gate(a,b,c,r):
    return any(local(x,y,z,r) for x,y,z in ((a,c,b),(a,b,c),(b,a,c)))

