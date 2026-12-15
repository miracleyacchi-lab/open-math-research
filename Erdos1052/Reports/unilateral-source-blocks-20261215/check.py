from fractions import Fraction as F
from math import prod,isqrt

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
def val(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def height(x): return max(x.numerator,x.denominator)
def verify_factors(items):
    items=sorted(items); T=prod((f for _,f in items),start=F(1)); P=F(1); m=len(items); U=4*m*3**m
    for t,f in items:
        assert abs(T/P-1)<=F(U,t)
        if T!=P: assert abs(T/P-1)>=F(1,height(T)*height(P))
        assert height(P*f)<=height(P)*height(f)
        P*=f
    assert P==T
    return m
examples=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,5:4,**{p:1 for p in (3,7,11,13,19,37,79,109,157,313)}}]
rows=blocks=prefixes=0
for E in examples:
    assert all(prime(p) for p in E)
    assert prod(p**f+1 for p,f in E.items())==2*prod(p**f for p,f in E.items())
    S={p for p in E if p==2 or E[p]>1}; P=set(E)-S
    supplier={p:next(q for q,f in E.items() if (q**f+1)%p==0) for p in P}
    assert all(sum((q**f+1)%p==0 for q,f in E.items())==1 for p in P)
    def owner(p):
        while p in P:p=supplier[p]
        return p
    allT=F(1)
    for q in S:
        V={p for p in P if owner(p)==q}; c={r:val(q**E[q]+1,r)+sum(val(p+1,r) for p in V) for r in S}
        T=F(q**E[q]+1,q**E[q])*prod((F(p+1,p) for p in V),start=F(1))
        assert T==prod((F(r)**(c[r]-E[q]*(r==q)) for r in S),start=F(1)); allT*=T; rows+=1
        pure={p:(p+1)//2 for p in V if (p+1)%2==0 and (p+1)//2 in V and supplier[(p+1)//2]==p}
        starts=V-set(pure); inv={v:k for k,v in pure.items()}; seen=set()
        L=sum(not any(supplier[r]==p for r in V) for p in V)
        K=sum(any(supplier[r]==p for r in V) and prod(r**val(p+1,r) for r in S)!=2 for p in V)
        assert len(starts)<=2*L+K
        signed=[(q**E[q],F(q**E[q]+1,q**E[q]))]; whole=signed.copy()
        for t in starts:
            path=[t]
            while path[-1] in inv:path.append(inv[path[-1]])
            assert not seen.intersection(path); seen.update(path); u=path[-1]
            B=prod((F(p+1,p) for p in path),start=F(1))
            assert B==F(t+1,t-1)*F(u-1,u) and 1<B<=F(t+1,t-1)
            assert len(path)-1<=t-2 and u<=t*2**t and height(B)<=2**(3*t)
            signed += [(t,F(t+1,t-1)),(u,F(u-1,u))]; whole.append((t,B)); blocks+=1
        assert seen==V and prod((f for _,f in signed),start=F(1))==T and prod((f for _,f in whole),start=F(1))==T
        prefixes+=verify_factors(signed)+verify_factors(whole)
    assert allT==2
chains=0
for t in range(3,502,2):
    if not prime(t):continue
    assert (2**(t-1)*(t-1)+1)%t==0
    p=t; B=F(1); i=0
    while prime(p):
        B*=F(p+1,p)
        assert B==F(t+1,t-1)*F(p-1,p) and i<=t-2 and height(B)<=2**(3*t)
        chains+=1;i+=1;p=2*p-1
print('known UPN source rows',rows,'blocks',blocks,'prefixes',prefixes,'prime chain prefixes',chains,'PASS')
