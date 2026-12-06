from collections import Counter
from fractions import Fraction
from itertools import combinations

def rank(A):
    if not A: return 0
    A=[list(map(Fraction,row)) for row in A]; k=0
    for j in range(len(A[0])):
        i=next((i for i in range(k,len(A)) if A[i][j]),None)
        if i is None: continue
        A[k],A[i]=A[i],A[k]; a=A[k][j]; A[k]=[x/a for x in A[k]]
        for i in range(k+1,len(A)):
            a=A[i][j]
            if a: A[i]=[x-a*y for x,y in zip(A[i],A[k])]
        k+=1
        if k==len(A):break
    return k

cnt=Counter()
for u in range(3,71):
    for v in range(u,101):
        for n in range(v,min(220,(u-1)*(v-1))+1):
            s=n+u+v-2; r=(n*u*v+s-1)//s; q,t=divmod(r,n); U,V=u-q,v-q
            assert q>=1 and 2*q<=u
            def f(k):
                A,B=max(0,U-k),max(0,V-k)
                return A*B-min(q,A)*min(q,B)
            def e(k):return max(0,f(k)-q*(n-2)-(t-k))
            d=e(0);cnt['formats_including_exceptions']+=1
            assert e(t)==0
            if d:
                cnt['positive_d']+=1
                assert t>0 and n*d<=t*(u+v-2)
                if e(1):cnt['positive_e1']+=1
                if t>=2:
                    cnt['positive_d_t_ge_2']+=1
                    assert e(2)==0
                else:assert d==1
            if u==3 and v==n and v%2:cnt['excluded_formats']+=1
print(dict(cnt))
# Exact rational 3-row, 2-label, d=2, m=3 counterexample.
edges=list(combinations(range(3),2)); coords=[(h,k) for h in range(3) for k in range(3) if h!=k]
for lam in [(1,2,3),(2,7,5),(-2,4,1)]:
    A=[[0]*6 for _ in range(6)]
    for j,(h,k) in enumerate(coords):
        A[edges.index(tuple(sorted((h,k))))][j]=1
        A[3+k][j]=lam[h]
    assert rank(A)==5
    for size in (1,2):
        for S in combinations(range(3),size):
            inds=[j for j,(h,k) in enumerate(coords) if h in S]
            assert rank([[row[j] for j in inds] for row in A])==2*size
    for size in (1,2,3):
        for S in combinations(range(3),size):
            inds=[j for j,(h,k) in enumerate(coords) if h in S]
            assert sum(rank([[row[j] for j in inds] for row in A[a:a+3]]) for a in (0,3))>=2*size
print('counterexample: 3 rational specializations; rank 5/6, all proper supports injective, all row cuts satisfied')
