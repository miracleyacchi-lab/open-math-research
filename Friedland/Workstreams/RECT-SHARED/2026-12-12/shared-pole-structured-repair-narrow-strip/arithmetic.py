# Arithmetic assertion of the uniform branch, independent of finite matrix searches.
def loc(b,T,q,p):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<u<L and 0<R and p<=q and S>=0):return False
    if v<=R:return True
    K,J=L-u,v-R;d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    ker=sum(m*n*max(0,s-t) for m,s in [(G,d),(A,d+1)] for n,t in [(D,e),(B,e+1)])
    if ker<=p and all(s-t<=3*t+1 for m,s in [(G,d),(A,d+1)] for n,t in [(D,e),(B,e+1)] if m and n):return True
    if (d,e)==(1,0) and D<=2*B:return True
    if d!=e or not min(A,G,B,D):return False
    if A<=G or B<=D:return True
    if d>=1 and 3*A<=4*G:return True
    if q-p>=A and 3*A>=4*G:return True
    return False
def cover(b,c):
    r=(3*b*c+b+c)//(b+c+1);s=c-b
    if s==1:return True
    K=2*r-3*b;u=2*b-r;J=3*c-2*r;R=r-c
    assert K>=s and u>=1 and J>0 and R>=u
    d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    ok=loc(b,c,r,r) or (loc(b,b+1,r,b+u) and loc(b,c-b-1,r,K))
    outside=not(d==e==0 and G<A and 3*A<4*G and D<B)
    assert not outside or ok
    assert ok or 26*b<15*r and 4*r<7*b
    return ok
if __name__=='__main__':
    n=k=0
    for b in range(5,1001):
        for c in range(b+1,2*b-2):
            n+=1;k+=cover(b,c)
        if b in (400,1000):print(b,n,k)
