"""Finite sanity checks on known solutions only. Python 3 with SymPy."""
from sympy import factorint, Matrix
from math import prod
assert __debug__
def val(n,p):
    e=0
    while n%p==0:
        n//=p
        e+=1
    return e
for n in [6,60,90,87360,146361946186458562560000]:
    f={int(p):int(e) for p,e in factorint(n).items()}
    K=sum(f.values())-2*len(f)+3
    a=f.pop(2)
    P=sorted(f)
    ts=[p**f[p] for p in P]
    assert (2**a+1)*prod(t+1 for t in ts)==2*n
    assert sum(val(t+1,2) for t in ts)==a+1
    assert K==a-len(P)+1+sum(e-1 for e in f.values())
    C=Matrix([[val(t+1,p) for p in P] for t in ts])
    assert all(sum(C[:,i])+val(2**a+1,p)==f[p] for i,p in enumerate(P))
    cuts=[]
    for Y in sorted(set(P+[3])):
        b=sum(p>Y for p in P)
        U=C[:len(P)-b,len(P)-b:]
        rho=U.rank()
        assert rho<=min(b,C.rank())
        assert K<=(2*Y)**(300*(b+1))
        if b<=Y:assert K<=2**b*(2*Y)**(100*(rho+1))
        for t in ts[:len(P)-b]:
            D=t+1
            for q in P[len(P)-b:]:D//=q**val(D,q)
            assert D.bit_length()<=Y**3
        cuts.append((Y,b,rho))
    print(n,K,C.rank(),cuts)
