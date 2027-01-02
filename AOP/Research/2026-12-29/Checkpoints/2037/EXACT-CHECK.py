from fractions import Fraction as F
from math import ceil,floor
def power(q,x):
    n=1
    while n<x:n*=q
    return n
def col(a,b,q):
    return power(q,ceil(F(a,b+1))+1)*power(6//q,b+1)
for K in (20,21,22):
    best=F(0)
    for t in range(K+1):
        a,b=max(t,K-t),min(t,K-t)
        q=3 if t>K-t else 2
        qs=(2,3) if t==K-t else (q,)
        for q in qs:
            v=F(col(a,b,q))*F(2,3)**t
            best=max(v,best)
    assert best==32
    T=F(2**K,32)
    assert T>=32768 and T>2*(26*547+2*(K+1))
    assert F(2**K,800)>547 and 2**(K-6)>547
    assert F(108*K,2**(K-1))<F(1,128)
    assert F(2049,2**K)+F(17*K,2**(K-1))<F(1,32)
    assert F(4097,2**K)+F(33*K,2**(K-1))<F(1,32)
    assert F(4*(K-1),5*(K-1)+1)>F(79,100)
    assert T/8>555 and F(2**K,8)>555 and T>=8192
    print('K',K,'normalized colors',best,'Tmin',T)
for m in (21,22,23):
    a=[F(2**m,(m+1)**3),F(2**(m-1)*(3*m+2),(4*m+1)**3),F(2**(m-1)*(3*m+2)+3*2**(m-2)*(3*m-2),(5*m+1)**3),F(2**m,24000)*F(5*m,5*m+1)**3]
    assert min(a)>84
    assert F(2**m,48)*F(97,100)*F(22,100)**2*F(1000,1001)**3>1500
    worst=[]
    for G in range(m,1000):
        z=G+1; gs=[ceil(F(G,2)),floor(F(2*G+1,3)),ceil(F(3*G,4)-F(1,2))]
        bounds=[]
        for g in gs:
            if G<2*m: v=F(2**(min(m,g)-1))
            else: v=F(2**(m-1)*(g-m+2),z)
            bounds.append(v)
        assert bounds[0]>max(36*G,27*G+2,4*G)
        assert bounds[1]>max(18*(3*G+2),27*G+2,6*G)
        assert bounds[2]>540*G
    c=F(2**(m-3),m*(m-1))
    assert F(3,16)*c>F(5*9*108,2*m)
    assert F(1,5)*c>F(5*9*108,2*m)
    assert F(16,289)*c>F(5*108*8,2*m*3)
    assert F(64*2**(m-2),81*m*2047)>9
    assert F(2**(m-1),32)>5*F(2047*17,16)
    assert F(16,289)*c*m*2>30**2
    assert 9*m>108 and 9*m*2>16**2
    print('m',m,'uniform',float(min(a)),'dominant constants',float(F(3,16)*c),float(F(1,5)*c),float(F(16,289)*c))
assert F(31,32)**2*1500>36**2
assert 1500**2>108**3
assert 1500**3*1001>4*540**4
assert 84*22>30**2 and 84**2>6**3
assert F(5*5**3,4**3*16)<1
print('PASS finite exact arithmetic only')
