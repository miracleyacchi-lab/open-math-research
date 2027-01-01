"""Python 3, SymPy. Exact integer checks, with assertions enabled."""
from sympy import Matrix, factorint
from math import prod
assert __debug__
def val(x,p):
    c=0
    while x%p==0:
        x//=p
        c+=1
    return c
def components(V,C):
    reach={i:{j for j in V if i==j or C[i,j]} for i in V}
    for j in V:
        for i in V:
            if j in reach[i]:reach[i]|=reach[j]
    return sorted({tuple(j for j in sorted(V) if j in reach[i] and i in reach[j]) for i in V})
def audit(n):
    F=factorint(n)
    a=F.pop(2)
    p=sorted(F)
    t=[q**F[q] for q in p]
    k=len(t)
    V=set(range(k))
    assert (2**a+1)*prod(x+1 for x in t)==2*n
    C=Matrix([[val(x+1,q) for q in p] for x in t])
    W={(i,j):p[j]**int(C[i,j]) for i in V for j in V}
    W.update({(-1,j):p[j]**val(2**a+1,p[j]) for j in V})
    def cut(S):
        A=prod(W[i,j] for i in S|{-1} for j in V-S)
        B=prod(W[i,j] for i in V-S for j in S)
        assert A*prod(t[i]+1 for i in V-S)==B*prod(t[i]*2**val(t[i]+1,2) for i in V-S)
        return A,B
    AB=[cut(set(range(l))) for l in range(k+1)]
    assert all(t[j]<=AB[j][0]*AB[j+1][1] for j in V)
    R={(i,j):C[:i,j:].rank() for i in range(k+1) for j in range(k+1)}
    P={(i,j):R[i+1,j]-R[i,j]-R[i+1,j+1]+R[i,j+1] for i in V for j in V}
    assert set(P.values())<={0,1}
    assert all(sum(P[i,j] for j in V)<=1 and sum(P[j,i] for j in V)<=1 for i in V)
    for mask in range(1<<k):
        L=[l for l in range(k) if mask>>l&1]
        pairs=[(i,j) for i,j in W if any(i<l<=j for l in L)]
        D=prod(W[i,j] for i,j in pairs)
        duplicate=prod(W[i,j] for l,r in zip(L,L[1:]) for i,j in W if i<l and r<=j)
        assert D*duplicate==prod(AB[l][0] for l in L)
        N=sum(P[i,j] for i,j in pairs if i>=0)
        assert N==sum(R[l,l] for l in L)-sum(R[l,r] for l,r in zip(L,L[1:]))
        for i,j in pairs:
            if i>=0 and P[i,j]:
                last=max(l for l in L if i<l<=j)
                assert any(C[i,z] for z in range(last,k))
    def cycles(U):
        return sum(sum(int(bool(C[i,j])) for i in T for j in T)-len(T)+1 for T in components(U,C))
    S=set()
    g=cycles(V)
    u=0
    order=[]
    while V-S:
        A,B=cut(S)
        U=V-S
        choices=[i for i in sorted(U) if cut(S|{i})[0]<=A]
        if choices:i=choices[0]
        else:
            T=next(T for T in components(U,C) if all(not C[i,j] for i in U-set(T) for j in T))
            i=min(T,key=lambda j:t[j])
            assert len(T)>1 and t[i]<=2*k*A
            u+=1
        newA,newB=cut(S|{i})
        assert t[i]<=A*newB and newA<=2*k*A*A
        assert cycles(U-{i})<=cycles(U)-int(not choices)
        S.add(i)
        order.append(t[i])
    assert u<=g
    print(n,k,2**k,C.rank(),sum(P[i,j] for i,j in P if i<j),max(a for a,b in AB),g,u,order)
for n in [6,60,90,87360,146361946186458562560000]:audit(n)
