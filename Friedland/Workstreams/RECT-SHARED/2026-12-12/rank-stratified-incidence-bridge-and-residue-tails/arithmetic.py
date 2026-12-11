# Compact transcription; executed code and logs in archive.
def C(k,R,m):
    a=max(0,min(k,m,(k+m-R)//2)); b=max(0,min(k,m,a+1))
    return min((k-t)*(m-t)+t*R for t in (a,b))
def E(k,U,R,N,H):
    if U==0 or N==0:return 0
    if k==0 or R==0:return U*N
    if k*R>=U*N and H*min(k,R)>=4*(U+N):return 0
    return max(0,max(s*(U+N-s)-C(k,R,H*s) for s in range(1,min(U,N)+1)))
def bridge(b,T,q,p):
    u,v,L,R=2*b-q,2*T-p,q-b,p-T
    S=q*T+p*(b+1)-3*b*T
    if not(0<R and 0<u<=L and v>0 and p<=q and S>=0):return False
    H=min(q//u-2,(v+R-1)//R)
    if H<=0:return False
    if L>=H*u:return L*R-u*min(v,H*R)<=S
    if v>=H*R:return True
    return min(E(H*u-L,u,R,H*R-v,H),E(u,L,v,R,H))<=S
def family(a,j,S,h):
    s=a-3;w=a-1
    assert h>=8*j*j+2*(S+a)+20 and (a*h*h-3*h-s-S)%j==0
    b=(a*h*h-3*h-s-S)//j-h
    c=w*b-a*h+2+j; r=w*b-h-s
    assert a<=b<c<w*(b-1)
    assert r*(a+b+c-2)-a*b*c==S+s*(r-c)<a+b+c-2
    assert bridge(b,b+1,2*b-h,b+h)
    assert bridge(b,b-a*h-s+1+j,2*b-h,b-w*h-s)
    return a,b,c,r
