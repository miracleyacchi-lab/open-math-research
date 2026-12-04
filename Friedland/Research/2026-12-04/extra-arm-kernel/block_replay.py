"""Exact rational replay of the two abstract block examples (stdlib)."""
from fractions import Fraction
from itertools import combinations, product
def rank(cols):
    if not cols: return 0
    A=[list(map(Fraction,row)) for row in zip(*cols)]
    k=0
    for j in range(len(cols)):
        idx=next((i for i in range(k,len(A)) if A[i][j]),None)
        if idx is None: continue
        A[k],A[idx]=A[idx],A[k]
        v=A[k][j]; A[k]=[x/v for x in A[k]]
        for i in range(k+1,len(A)):
            v=A[i][j]; A[i]=[x-v*y for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A): break
    return k
e1=(1,0,0);e2=(0,1,0);e3=(0,0,1)
X=((1,0,1),(0,1,1))
for third,expected in [((e1,(0,1,1)),5),((e2,e3),6)]:
    U=[(e1,e2),(e1,e3),third]
    for k in range(1,4):
        for S in combinations(range(3),k):
            assert 2*k<=2*rank([v for j in S for v in U[j]])
    T=[tuple(X[i][j]*v[k] for i,k in product(range(2),range(3))) for j in range(3) for v in U[j]]
    assert rank(T)==expected
    print("whole-row cuts pass; exact rank",expected)
