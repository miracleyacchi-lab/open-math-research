from itertools import product, combinations, combinations_with_replacement
from collections import Counter
from random import Random


def rank(rows,p):
    B={}
    for row in rows:
        row=[x%p for x in row]
        for i,b in sorted(B.items()):
            c=row[i]
            if c: row=[(x-c*y)%p for x,y in zip(row,b)]
        j=next((j for j,x in enumerate(row) if x),None)
        if j is not None:
            inv=pow(row[j],-1,p); B[j]=[x*inv%p for x in row]
    return len(B)

def mul(f,l,p):
    g={}
    for e,c in f.items():
        for j,a in enumerate(l):
            if a and e[j]<2:
                d=e[:j]+(e[j]+1,)+e[j+1:]
                g[d]=(g.get(d,0)+c*a)%p
    return {e:c for e,c in g.items() if c}

def basis(n,d): return [e for e in product(range(3),repeat=n) if sum(e)==d]

def matrix(n,d,l,k,p):
    E=basis(n,d); T=basis(n,d+k); C=[]
    for e in E:
        f={e:1}
        for _ in range(k): f=mul(f,l,p)
        C.append(f)
    return [[f.get(t,0) for f in C] for t in T],E

def squared(l,p):
    f={(0,)*len(l):1}
    return mul(mul(f,l,p),l,p)

def mv(A,v,p): return [sum(a*b for a,b in zip(r,v))%p for r in A]

def check():
    rng=Random(20261217); counts=Counter()
    for p in (5,7,11):
        for n in range(3,7):
            for s in range(2,n+1):
                for _ in range(5):
                    l=[rng.randrange(1,p) if i<s else 0 for i in range(n)]
                    A,E=matrix(n,2,l,3,p)
                    null=len(E)-rank(A,p)
                    expected=(3+n-2 if s==2 else 3 if s==3 else int(p==5))
                    assert null==expected,(p,n,s,null,expected)
                    if s>=4 and p==5:
                        H=squared(l,p); assert not any(mv(A,[H.get(e,0) for e in E],p))
                    if s==3:
                        # restricting H to any proper subset of the active coordinates:
                        for J in combinations(range(3),2):
                            ids=[i for i,e in enumerate(E) if all(e[j]==0 for j in range(n) if j not in J)]
                            B=[[r[i] for i in ids] for r in A]
                            assert len(ids)-rank(B,p)==1
                            u,v=J
                            H={tuple(2*int(j==u) for j in range(n)):l[u]**2,
                               tuple(int(j==u or j==v) for j in range(n)):-l[u]*l[v],
                               tuple(2*int(j==v) for j in range(n)):l[v]**2}
                            assert not any(mv(A,[H.get(e,0) for e in E],p))
                            w=[l[j] if j in J else 0 for j in range(n)]
                            assert not mul(H,w,p)
                    counts['single-form kernel dimensions']+=1
    # A support-three form and a support-two form meeting in <=1 coordinate
    # have no common quadratic annihilator (any field, checked here in prime fields).
    for p in (5,7,11):
        n=5; L=[1,1,1,0,0]; A,E=matrix(n,2,L,3,p)
        for S in combinations(range(n),2):
            if set(S)<=set(range(3)):continue
            for a in range(1,p):
                M=[0]*n;M[S[0]]=1;M[S[1]]=a
                B,_=matrix(n,2,M,3,p)
                assert rank(A+B,p)==len(E),(p,S,a)
                counts['triple and external pair']+=1
    # Two different triple supports meeting in two coordinates have at most
    # a one-dimensional common kernel, and if nonzero it has a linear annihilator.
    for p in (5,7,11):
        n=4;L=[1,1,1,0]; A,E=matrix(n,2,L,3,p)
        for a,b in product(range(1,p),repeat=2):
            M=[1,a,0,b]; B,_=matrix(n,2,M,3,p)
            d=len(E)-rank(A+B,p)
            assert d<=1
            if d:
                H={(2,0,0,0):1,(1,1,0,0):-1,(0,2,0,0):1}
                assert not any(mv(A+B,[H.get(e,0) for e in E],p))
                assert not mul(H,[1,1,0,0],p)
            counts['overlapping triple supports']+=1
    for k,v in counts.items(): print(k,v,'PASS')
    print('TOTAL',sum(counts.values()),'PASS')
if __name__=='__main__':check()
