from functools import lru_cache
@lru_cache(None)
def bridge(w,u,A,C,B):
    if min(u,A,C,B)==0:return 0
    if w==1:return min(u,A)*min(C,B)
    if u>=A and B>=C:return A*C
    if u<=A and B<=C:return u*B
    if u>A and B<C:return bridge(w,A,u,B,C)
    assert u<A and C<B
    if A>=w*u or B>=w*C:return min(u*B,A*C,w*u*C)
    if A<=(w-1)*u or B<=(w-1)*C:return min(u*B,A*C)
    d,e=w*u-A,w*C-B
    assert 0<d<u and 0<e<C
    return u*B-d*C+bridge(w,d,u,e,C)
@lru_cache(None)
def defect(A,G,D,B,m):
    if min(A,G,D,B)==0:return G*B
    if A<=G or D>=B:return G*B-min(A,G)*min(D,B)
    return A*(B-D)-bridge(m+1,A-G,A,B-D,B)
def bal(n,k):
    d,r=divmod(n,k);return [(k-r,d),(r,d+1)]
def profile(b,T,q,p):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<u<L and 0<R<v and p<=q and S>=0):return
    K,J=L-u,v-R
    dl,A=divmod(u,K);dr,B=divmod(R,J)
    return u,R,K,J,dl,dr,A,B,S
@lru_cache(None)
def local(b,T,q,p):
    f=profile(b,T,q,p)
    if f is None:return False
    u,R,K,J,dl,dr,A,B,S=f
    Ls,Rs=bal(u,K),bal(R,J)
    ker=sum(n*k*max(s-t,0) for n,s in Ls for k,t in Rs)
    if ker<=p and all(s-t<=3*t+1 for n,s in Ls for k,t in Rs if n and k):return True
    if dl!=dr or not min(A,B,K-A,J-B):return False
    return defect(min(A,q-p),K-A,J-B,B,3*dl+4)<=S
@lru_cache(None)
def pole(b,T,q,p):
    f=profile(b,T,q,p)
    if f is None:return False
    u,R,K,J,d,dr,A,B,S=f
    G,D=K-A,J-B
    if d!=dr or not min(A,B,G,D):return False
    W=min(3*d+1,d+1 if G<A else 2*d+2 if G<2*A else 3*d+1)
    return bridge(W,A,G,B,D)>=G*B-S
def combined(b,T,q,p):return local(b,T,q,p) or pole(b,T,q,p)
def scan(limit=400):
    count=direct0=direct=old=full=po=union0=union=0
    for b in range(5,limit+1):
        for c in range(b+1,2*b-2):
            r=(3*b*c+b+c)//(b+c+1);h=2*b-r
            d0=local(b,c,r,r);d=combined(b,c,r,r)
            count+=1;direct0+=d0;direct+=d;po+=pole(b,c,r,r)
            ps=[(b,b+1,r,b+h),(b,c-b-1,r,b-2*h)] if c>=b+2 else []
            x=bool(ps) and all(local(*p) for p in ps);y=bool(ps) and all(combined(*p) for p in ps)
            old+=x;full+=y;union0+=d0 or x;union+=d or y
    print(count,direct0,direct,po,old,full,union0,union)
if __name__=='__main__':scan()
