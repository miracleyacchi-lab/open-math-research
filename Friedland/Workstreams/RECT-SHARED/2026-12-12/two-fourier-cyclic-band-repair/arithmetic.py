from math import gcd
from functools import lru_cache
def bal(n,k):
    d,r=divmod(n,k);return [(k-r,d),(r,d+1)]
@lru_cache(None)
def old(A,G,D,B,m):
    if min(A,G,D,B)==0:return G*B
    if A<=G or D>=B:return G*B-min(A,G)*min(D,B)
    if G<=m:return max(0,G*B-A*D)
    c=sum(x*y*max(0,t-s) for x,s in bal(A-G,G) for y,t in bal(B-D,D))
    F=[0]+[10**100]*G
    for g in range(1,G+1):F[g]=min(F[g-z]+(z*B+D-1)//D for z in range(1,min(m,g)+1))
    return min(c,D*max(0,F[G]-A))
@lru_cache(None)
def aux(A,G,D,B,m):
    if min(A,G,D,B)==0 or A<=G or D>=B:return old(A,G,D,B,m)
    u,C=A-G,B-D
    a=sum(cnt*(s*C-min(B,C*min(s,m+1))) for cnt,s in bal(A,u))
    b=sum(cnt*(A-min(A,u*min(s,m+1))) for cnt,s in bal(B,C))
    P=A//gcd(A,u)
    Lmax=min(B,m+1,P)
    if Lmax>=min(B,P):c=max(0,A*C-u*B)
    else:
        c=A*C
        for ell in range(1,Lmax+1):
            t,s=divmod(B,ell)
            v=sum(max(0,C-t*(((i+1)*u)//A-((i+1-ell)*u)//A)-(((i+1)*u)//A-((i+1-s)*u)//A)) for i in range(A))
            c=min(c,v)
    return min(a,b,c)
def fourier(A,G,D,B,m):
    if not (0<G<A and 0<D<B):return False
    u,C=A-G,B-D
    return m*u>=A-gcd(A,u) if u*B>=A*C else m*C>=B-gcd(B,C)
def params(b,T,q,p):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<u<L and 0<R<v and T<=p<=q and S>=0):return
    K,J=L-u,v-R
    d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    if d!=e or not min(A,B,G,D):return
    return min(A,q-p),G,D,B,3*d+4,S
def compare(limit):
    tested=o=a=f=both=0
    for b in range(5,limit+1):
        for c in range(b+2,2*b-2):
            r=(3*b*c+b+c)//(b+c+1);h=2*b-r
            ps=[params(b,b+1,r,b+h),params(b,c-b-1,r,b-2*h)]
            if any(p is None for p in ps):continue
            tested+=1
            oldv=[old(*p[:-1]) for p in ps]
            auxv=[min(v,aux(*p[:-1])) for p,v in zip(ps,oldv)]
            fv=[min(v,max(0,p[1]*p[3]-p[0]*p[2])) if fourier(*p[:-1]) else v for p,v in zip(ps,oldv)]
            sl=[p[-1] for p in ps]
            o+=all(v<=s for v,s in zip(oldv,sl));a+=all(v<=s for v,s in zip(auxv,sl))
            f+=all(v<=s for v,s in zip(fv,sl));both+=all(min(x,y)<=s for x,y,s in zip(auxv,fv,sl))
    print(tested,o,a,f,both)
if __name__=='__main__':compare(400)
