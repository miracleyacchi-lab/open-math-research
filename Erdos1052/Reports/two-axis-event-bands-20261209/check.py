from fractions import Fraction as F
from math import prod, isqrt

def g(z): return z+2*((z+15).bit_length())+6
def U(s): return s<<s
def L(t):
    k=(t+1)//2
    return 1+k*(k+1)//2

def fac(n):
    a=[]; d=2
    while d*d<=n:
        while n%d==0: a.append(d); n//=d
        d+=1 if d==2 else 2
    if n>1:a.append(n)
    return a

def v(n,p):return fac(n).count(p)
def abundance(P):return prod((F(p+1,p) for p in P),start=F(1))
def forest(a,e):
    todo=[(q,2) for q in fac(2**a+1) if q not in (2,5)]+[(q,5) for q in fac(5**e+1) if q not in (2,5)]
    roots={q:b for q,b in todo}; P={}; children={}
    while todo:
        p,b=todo.pop()
        if p in P:return None
        P[p]=b; children[p]=[q for q in fac(p+1) if q not in (2,5)]
        todo.extend((q,b) for q in children[p])
    return P,children,roots

def order(b,r):
    k=1; x=b%r
    while x!=1: x=x*b%r; k+=1
    return k

def events(P,ch,roots):
    up={c:p for p,cs in ch.items() if len(cs)==1 and p+1==2*cs[0] for c in cs}
    special=[]; simple=[]; covered=[]
    for s in P.keys()-set(up.values()):
        r=s; path=[s]
        while r in up:r=up[r];path.append(r)
        assert r<U(s)
        covered+=path
        if not ch[s] and r in roots:
            b=roots[r]; d=order(b,r)//2
            assert pow(b,d,r)==r-1 and 2*d+1<=r
            simple.append((b,d,path))
        else:special.append((s,path))
    assert sorted(covered)==sorted(P)
    return special,simple

for z in range(2001):
    m=g(z); assert 4*(m*m+6*m+13)<1<<(m-z)
for t in range(2,101):
    assert sum(1 for w in range(t//2+1) for h in range(1,t-2*w+1) if (h+w)%2)+1<=L(t)
for u in range(1,101):
    assert sum((F((j+2)**2,2**(j+2)) for j in range(u,u+30)),F(0)) < F(u*u+6*u+11,2**(u+1))
rat=0
for R in range(1,41):
    for n in range(R,2*R):
        for b in range(1,121):
            delta=F(2*b,b+1)-F(n,R)
            if delta>0: assert delta>=F(1,4*R*R); rat+=1
count=geo=phase=0
for a in range(1,19):
    for e in range(1,8):
        data=forest(a,e)
        if data is None:continue
        P,ch,roots=data; S,D=events(P,ch,roots); count+=1
        for s0 in range(1,5):
            for d0 in range(1,4):
                V=max(U(s0),5**d0+1)
                for m in range(1,9):
                    M=1<<m; C=(U(M)-1)//2
                    if not any(s0<s<=M for s,_ in S) and not any(d0<d<=C for _,d,_ in D):
                        assert not any(V<p<=M for p in P);geo+=1
for a,e in [(2,1),(6,1),(18,4)]:
    P,ch,roots=forest(a,e)
    assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
    X=v(2**a+1,5)+sum(v(p+1,5) for p in P if P[p]==2)
    Y=sum(v(p+1,2) for p in P if P[p]==5)
    for b,c,N,Z,B in [(2,5,a,Y,X),(5,2,e,X,Y+1)]:
        S={p for p in P if P[p]==b}; T=F(c**B,b**Z)
        assert T==(1+F(1,b**N))*abundance(S)
        for cutoff in [0]+sorted(S):
            A={p for p in S if p<=cutoff}; H=sum(v(p+1,b) for p in A)
            assert T-abundance(A)>=F(1,b**(Z+H))
            if N-Z-H >= (2 if b==2 else 1):assert abundance(S)-abundance(A)>F(1,2*b**(Z+H))
            phase+=1
print('threshold=2001 parity=99 shell=100 rational=%d admissible_forests=%d event_geometry=%d exact_E=3 source_prefix=%d PASS'%(rat,count,geo,phase))
