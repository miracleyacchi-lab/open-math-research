from fractions import Fraction as F
from math import prod
from functools import lru_cache

@lru_cache(None)
def factor(n):
    d, out = 2, {}
    while d*d <= n:
        while n % d == 0:
            out[d] = out.get(d, 0)+1
            n //= d
        d = 3 if d == 2 else d+2
    if n>1:
        out[n] = out.get(n, 0)+1
    return out

def closure(Q):
    f = factor(Q)
    if any(v!=1 for p,v in f.items() if p!=5):
        return None
    roots = sorted(p for p in f if p!=5)
    todo, seen, rows = roots[:], set(roots), {}
    while todo:
        p=todo.pop()
        f= factor(p+1)
        C=tuple(c for c in f if c not in (2,5))
        if any(f[c]!=1 or c in seen for c in C):
            return None
        seen.update(C); todo.extend(C)
        rows[p]=(f[2],f.get(5,0),C)
    if prod(F(p+1,p) for p in seen)>=2:
        return None
    return roots, rows

def check(Q,M,m,ell,data):
    roots,rows=data
    assert all(p%(2*M)==1 for p in roots)
    assert all(pow(2,M,p)==p-1 for p in roots)
    c=factor(Q).get(5,0)
    H=sum(h for h,w,C in rows.values())
    W=c+sum(w for h,w,C in rows.values())
    assert Q*prod(F(p+1,p) for p in rows)==2**H*5**W
    assert H <= (M-m if m else M+1)
    G=set(); stack=roots[:]; boundary=[]
    while stack:
        p=stack.pop()
        assert p%ell==1 and p not in G
        G.add(p)
        for s in rows[p][2]:
            if s%ell==1:
                stack.append(s)
            else:
                boundary.append(s)
                assert ell%2==0 or p!=2*s-1
    assert len(boundary)==len(set(boundary))
    h=sum(rows[p][0] for p in G)
    w=sum(rows[p][1] for p in G)
    A=5**(w+c)*prod(boundary)
    FG=prod(F(p+1,p) for p in G)
    assert A%2==1 and Q*FG==2**h*A
    assert FG-1<=2*sum((F(1,p) for p in G),F(0))
    L=sum((F(1,i) for i in range(1,M+2)),F(0)) # tighter than analytic L
    assert FG-1 <= 2*L/ell
    S1=(1+F(1,2**M))*FG
    B=(2**m+1)*A if m else A
    assert S1==B*F(2)**(h-M)>1
    assert S1-1 >= F(1,B)
    assert S1-1 <= FG-1+F(2,2**M)
    if m:
        S0=F(Q,2**(M-m))*FG
        assert S0==A*F(2)**(h-(M-m))>F(1,2)
        if S0==1:
            assert A==1 and not boundary and G==set(rows)
            assert (m,M//m) in ((1,3),(1,5),(1,7),(2,3))
        else:
            assert abs(S0-1)>=F(1,2*A)
            assert abs(S0-1)<=FG-1+F(1,2**m)
            if 2**m>=4*A:
                assert ell<=8*A*L
            else:
                assert B<=5*A*A
                if 2**(M-1)>=10*A*A:
                    assert ell<=20*A*A*L
                else:
                    assert ell<=20*A*A
    assert ell<=20*A*A*L
    if ell==2*M:
        assert M<=400*A**3
    if m==2 and M//m in (3,5,7,11,13,17,19):
        assert ell<=20*A*L
    return A, len(boundary)

n=accepted=cuts=nontrivial=0
for b in (1,2,4,8,16,32):
    packets=[(b,None,2**b+1)]
    for q in (3,5,7,11,13,17,19,23,29,31):
        d=q
        while b*d<=35:
            M=b*d; m=M//q
            packets.append((M,m,(2**M+1)//(2**m+1)))
            d*=q
    for M,m,Q in packets:
        n+=1
        data=closure(Q)
        if m and any((2**m+1)%p==0 for p in factor(Q) if p!=5): continue
        if data is None: continue
        accepted+=1
        for ell in range(2,2*M+1):
            if (2*M)%ell: continue
            A,N=check(Q,M,m,ell,data)
            cuts+=1; nontrivial+=(N>0)
print('candidate source packets:',n)
print('admissible complete local forests:',accepted)
print('exact congruence cuts:',cuts)
print('nonempty boundaries:',nontrivial)
for a in (2,6,18):
    b=a&-a
    u=a//b
    selected=[(b,None,2**b+1)]
    for q,j in factor(u).items():
        M=b*q**j; m=M//q
        selected.append((M,m,(2**M+1)//(2**m+1)))
    As=[]; used=set()
    for M,m,Q in selected:
        data=closure(Q); assert data is not None
        assert not used.intersection(data[1]); used.update(data[1])
        As.append(check(Q,M,m,2*M,data)[0])
    At=prod(As)
    assert a<=400**4*At**9
    print('aggregate example a=',a,'A*=',At,'components=',As)
print('PASS exact local identities and integer-bound replays; not a proof by enumeration')
