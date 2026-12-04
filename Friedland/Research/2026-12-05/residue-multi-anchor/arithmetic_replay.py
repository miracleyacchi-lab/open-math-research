"""Small arithmetic replay; full literal finite-field scripts in conversation ZIP."""
from itertools import product
from functools import lru_cache
def ceildiv(x,y):return (x+y-1)//y
def interval(D,e,k):
    m=min(D,e);N=D*k-1
    return N,ceildiv(D*(k-1),m),N-ceildiv(k*(D-1),m)
def capacity(D,e,s,B,C):
    g=min(B,C)
    if not g:return 0
    k,l=divmod(max(B,C),g);m=min(D,e)
    return (g-l)*min(s*(k+1),m)+l*min(s*(k+2),m)
n=strict=0
for D,e in product(range(2,31),repeat=2):
    for k in range(1,e+1):
        N,L,U=interval(D,e,k);assert 0<=L<=U<=N
        for B in {L,U,(L+U)//2}:
            C=N-B;m=min(D,e)
            pb=max(0,B-(m-1)*C);pc=max(0,C-(m-1)*B)
            assert pb<=k-1 and pc<=D-1 and not(pb and pc)
            b,c=B-pb,C-pc
            assert b+c==0 or (min(b,c)>0 and max(b,c)<=(m-1)*min(b,c))
            assert D*(e-k+e*B)+e*D*C+D*k==D*k*D*e
            n+=1;strict+=not (B>0 and C>0 and max(B,C)<=(m-1)*min(B,C))
print('interval checks',n,'outside old ratio',strict)
n=0
for m in range(2,13):
    for s in range(1,7):
        @lru_cache(None)
        def opt(b,c):
            if not b or not c:return 0 if b==c==0 else -10**6
            return max(min(s*(i+j),m)+opt(b-i,c-j) for i in range(1,b+1) for j in range(1,c+1))
        for B in range(1,13):
            for C in range(1,13):
                assert opt(B,C)==capacity(m,m,s,B,C);n+=1
print('mixed capacity DP',n)
for x,y in product([1,2],repeat=2):
    D,e,s=4*x,6*y,x*y
    assert D*(e-5*y)+e*(D-3*x)==10*s==capacity(D,e,s,5,5)
assert 12*140*138==805*(12+140+138-2)
print('irregular grid PASS')
