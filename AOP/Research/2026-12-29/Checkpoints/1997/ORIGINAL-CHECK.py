from fractions import Fraction as F
from math import ceil
def powmin(q,x):
    n=1
    while n<x:n*=q
    return n
colors=[]
for q in range(1,27):
    c=max(powmin(a,ceil((q-b)/(b+1))+1)*powmin(6//a,b+1) for b in range(q//2+1) for a in (2,3))
    colors.append(c)
assert colors==[3,6,9,12,12,18,18,36,36,36,36,36,36,36,72,72,72,72,72,108,108,108,108,108,108,108]
assert max(colors)==108
print('literal block colors:',colors)
for m in range(24,28):
    z=m+1
    v=[F(2**m,z**3), F(2**(m-1)*(3*m+2),(4*m+1)**3),F(2**(m-1)*(3*m+2)+3*2**(m-2)*(3*m-2),(5*m+1)**3),F(2**m,24000)*F(5*m,5*m+1)**3]
    assert min(v)>680
    assert F(2**m,48)*F(9,10)*F(15,100)**2*F(2048,2049)**3>1360
    assert F(16*2**(m-3),289*m*(m-1))>125
    assert F(64*2**(m-2),81*m*2047)>65
    for G in range(m,2048):
        z=G+1
        if G<2*m:
            small=2**((G+1)//2-1)
            mid=2**(ceil(F(3*G,4)-F(1,2))-1)
        else:
            small=F(2**(m-1))*(F(G,2)-m+2)/z
            mid=F(2**(m-1))*(F(3*G,4)-m+F(3,2))/z
        assert small>18*(3*G+2) and small>27*G+2
        assert mid>108*5*G
    assert 125*2*m>5*9*108
    assert 65*2*m*15>5*32*108
    assert 65*m*2>28**2
    print('m',m,'uniform lower',min(v),'quadratic ratios', F(16*2**(m-3),289*m*(m-1)),F(64*2**(m-2),81*m*2047))
    K=m-1
    T=F(2**K,108)
    assert F(108*K,2**(K-1))<F(1,1024)
    assert T>8192 and T>=2*(26*1055+2*(K+1))
    assert F(2**K,800)>1055 and 2**(K-6)>1055
    assert F(2049,2**K)+F(17*K,2**(K-1))<F(1,32)
    assert F(4097,2**K)+F(33*K,2**(K-1))<F(1,32)
    assert F(4*(K-1),5*(K-1)+1)>F(79,100)
    assert T/8>555 and F(2**K,8)>555 and T>=128
    print('K',K,'Tmin',T,'J/T cap', F(108*K,2**(K-1)))
assert F(45,46)**2*1360>36**2
assert 1360**2>(2*54)**3
assert 680**3*2049>4*(5*108)**4
assert 680*25>30**2
assert 680**3*25>4*2**4 # P' >2z² after medium
assert 680**2>6**3 # k3 P' >3z²
print('PASS all integer guards; no rank sweeps.')
