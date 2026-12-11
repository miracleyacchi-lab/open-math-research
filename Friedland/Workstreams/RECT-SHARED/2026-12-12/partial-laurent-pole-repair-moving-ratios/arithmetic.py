# Exact integer sufficient gates, transcribed from the executed archive.
# See PROOF.md; this compact file is not an additional executed certificate.
def C(k,R,m):
    a=max(0,min(k,m,(k+m-R)//2)); b=max(0,min(k,m,a+1))
    return min((k-t)*(m-t)+t*R for t in (a,b))
def E(k,U,R,N,H):
    if not U or not N:return 0
    if not k or not R:return U*N
    if k*R>=U*N and H*min(k,R)>=4*(U+N):return 0
    return max(0,max(s*(U+N-s)-C(k,R,H*s) for s in range(1,min(U,N)+1)))
def defect(u,L,v,R,H):
    if not L or not R:return 0
    if not u or not v or not H:return L*R
    if L>=H*u:return L*R-u*min(v,H*R)
    if R>=H*v:return L*R-v*min(u,H*L)
    if v>=H*R:return L*R-min(L,H*u)*R
    if u>=H*L:return L*R-min(R,H*v)*L
    return min(E(u,L,v,R,H),E(H*u-L,u,R,H*R-v,H),E(H*v-R,v,L,H*L-u,H))
def gate(b,T,q,p):
    u,L,v,R=2*b-q,q-b,2*T-p,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<u<L and 0<R<v and T<=p<=q and S>=0):return False
    K,J=L-u,v-R
    d,A=divmod(u,K);e,B=divmod(R,J);G,D=K-A,J-B
    if d!=e or not min(A,B,G,D):return False
    W=min(3*d+1,d+1 if G<A else 2*d+2 if G<2*A else 3*d+1)
    if defect(A,G,D,B,W)<=S:return True
    if d==0 and 0<G<A<=2*G and 0<D<B:
        s,a=divmod(D,B-D);t,b0=divmod(G,A-G)
        C0=sum(i*j*max(0,y-x) for i,x in ((B-D-a,s),(a,s+1)) for j,y in ((A-G-b0,t),(b0,t+1)))
        return C0<=S
    return False
def family(n,a):
    assert n>=1 and a in (3,4)
    if a==3:
        b,c,r,h=42*n+12,56*n+18,72*n+21,12*n+3
        T,P,S=14*n+5,18*n+6,6*n+3
    else:
        b,c,r,h=63*n+4,133*n+10,171*n+10,18*n+1
        T,P,S=7*n,9*n,48*n
    assert (5 if a==3 else a)<=b<c<(a-1)*(b-1)
    assert r*(a+b+c-2)-a*b*c==S<a+b+c-2
    assert (a-2)*(b+1)+T==c and (a-2)*(b+h)+P==r
    return a,b,c,r
