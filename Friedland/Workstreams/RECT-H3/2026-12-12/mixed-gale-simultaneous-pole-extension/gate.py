def plan(d,b,c,m):
    D=d*c-m;L=d+c-2;s=D-L;k=m-b
    if min(d,c)<4 or not 1<=s<=L-2 or k<=0:return None
    q,h=divmod(D,s);e=m-k*q
    if e<=0:return []
    if e*s>k*h:return None
    cap={}
    for a,z in ((d,c),(c,d)):
        for j in range(1,min(h,z-4,a+z-4-s)+1):
            m0=m-j*(a-1)
            for ell in range(2,(a-1)//2+1):
                t=min(q,(h+(ell-1)*j)//s,m0-ell*q)
                if t>0:cap[ell]=max(cap.get(ell,0),t)
    f=[0]*(k+1);pre=[1]*(k+1)
    for i in range(1,k+1):
        f[i]=f[i-1]
        for ell,t in sorted(cap.items()):
            if ell<=i and f[i-ell]+t>f[i]:
                f[i]=f[i-ell]+t;pre[i]=ell
    if f[k]<e:return None
    out=[];i=k
    while i:
        ell=pre[i];t=min(e,cap.get(ell,0));e-=t
        out.append((ell,t));i-=ell
    assert e==0
    return out
def gate(a,b,c,r):
    return any(plan(d,B,C,r) is not None for d,B,C in ((a,c,b),(a,b,c),(b,a,c)))

