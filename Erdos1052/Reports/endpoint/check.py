from itertools import combinations_with_replacement
from math import prod
count=0
for k in range(1,6):
    for t in combinations_with_replacement(range(2,21),k):
        P=prod(t)
        N=prod(v+1 for v in t)
        for A in range(2,11):
            B=A*P//N
            if B==0:continue
            g=A*P-B*N
            if not g:
                X=A**(2**(k-1))
                assert A*P<=X*(X-1)
                B-=1
            if B:
                assert (A*P-B*N)*A**(2**k)>=A*P
            count+=1
print('tested',count)
for A in range(2,12):
    for k in range(1,9):
        t=[A**(2**j) for j in range(k)]
        assert A*prod(t)-(A-1)*prod(v+1 for v in t)==1
        t[-1]-=1
        assert A*prod(t)==(A-1)*prod(v+1 for v in t)
        X=A**(2**(k-1))
        assert A*prod(t)==X*(X-1)
print('boundary families OK')
for n in (6,60,90,87360,146361946186458562560000):
    from sympy import factorint
    f=factorint(n)
    X=2**(2**(len(f)-1))
    assert 2*n<=X*(X-1)
    print('n, k, K, bound on K:',n,len(f),sum(f.values())-2*len(f)+3,2**len(f)-2*len(f)+1)
