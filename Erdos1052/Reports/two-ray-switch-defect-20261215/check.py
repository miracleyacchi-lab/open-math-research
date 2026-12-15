from itertools import product
from math import gcd
S=[2,4,10,20,50]
count=0
for A,D,p,q,M,N,m,n in product([1,2,5],[1,3,7],[7,11],[13,19],[1,2,10],[1,4,5],S,S):
    r0=D*p*q-A*M*N
    pp=m*p-1; MM=m*M
    r1=D*pp*q-A*MM*N
    qq=n*q-1; NN=n*N
    r2=D*pp*qq-A*MM*NN
    assert r1==m*r0-D*q and r2==n*r1-D*pp
    assert m*n*r0*r1-m*r0*r2-n*r1*r1-D*A*MM*N+r1*(r2-D)==0
    rr=D*(n*pp-1)*q-A*n*MM*N
    assert m*r0-n*r1==r1-rr
    if gcd(A*M*N,D)==1:
        assert gcd(r0,D)==1
    count+=1
print('ARITHMETIC_CASES',count)
