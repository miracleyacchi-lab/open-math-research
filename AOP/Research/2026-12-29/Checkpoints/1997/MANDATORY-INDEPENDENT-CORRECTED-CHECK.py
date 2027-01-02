#!/usr/bin/env python3
"""Independent scalar guard check only. No tensor-rank operations."""
from fractions import Fraction as F

def iceil(a,b): return -(-a//b)
def next_power(radix,value):
    p=1
    while p<value:p*=radix
    return p

colors=[]
for q in range(1,27):
    c=max(next_power(h,iceil(q-b,b+1)+1)*next_power(6//h,b+1)
          for b in range(q//2+1) for h in (2,3))
    colors.append(c)
assert max(colors)==108 and max(colors[:7])==18 and next_power(2,9)==16
print('all color maxima',colors)
for m in range(24,28):
    # Endpoint/positive-e2/e3 lower bounds for uniform product sector.
    bounds=(F(2**m,(m+1)**3), F(2**(m-1)*(3*m+2),(4*m+1)**3),
            F(2**(m-1)*(3*m+2)+3*2**(m-2)*(3*m-2),(5*m+1)**3),
            F(2**m,24000)*F(5*m,5*m+1)**3)
    strong=F(2**m,48)*F(9,10)*F(15,100)**2*F(2048,2049)**3
    assert min(bounds)>680 and strong>1360
    assert 2048>=10*m and 2048>=10*(m-2)
    dominant1=F(16*2**(m-3),289*m*(m-1))
    dominant2=F(64*2**(m-2),81*m*2047)
    assert dominant1>125 and dominant2>65
    assert F(125*2*m,9*108)>5 and F(65*2*m*15,32*108)>5
    assert 65*m*2>28**2
    slacks=[]; mids=[]
    for G in range(m,2048):
        z=G+1
        if G<2*m:
            # IMPORTANT cap by surviving physical axis count: if final G' >= m,
            # there are only m real factors, not G' binary factors.
            small=2**(min(m,iceil(G,2))-1)
            mid=2**(min(m,iceil(3*G-2,4))-1)
        else:
            small=F(2**(m-1))*(F(G,2)-m+2)/z
            mid=F(2**(m-1))*(F(3*G,4)-m+F(3,2))/z
        assert small>18*(3*G+2) and small>27*G+2
        assert mid>108*5*G
        slacks.append(min(small-18*(3*G+2),small-(27*G+2)))
        mids.append(mid-108*5*G)
    K=m-1
    N=2**K
    T=F(N,108)
    JoverT=F(108*K,2**(K-1))
    assert JoverT<F(1,1024)
    assert T>=8192 and T>=2*(26*1055+2*(K+1))
    assert N>=800*1055 and 2**(K-6)>=1055
    assert T>=128*32 and T/8>=555 and F(N,8)>=555
    assert T*(1-28*JoverT)>=1
    assert F(2049,N)+F(17*K,2**(K-1))<F(1,32)
    assert F(4097,N)+F(33*K,2**(K-1))<F(1,32)
    assert F(4*(K-1),5*(K-1)+1)>F(79,100)
    assert F(79,100)-F(1,32)>F(3,4)>F(2,3)+F(2,N)
    assert F(2,3)+F(2,N)<F(67,100)
    # Full-cluster reserve (uses T<=N/(K+1), actual h<=2N/3).
    assert F(2,3)+F(25,800)+F(6,128)+F(10,64)+F(2*(K+1)+8,N)<F(11,12)
    print('m',m,'min uniform ratio',min(bounds),'min small path/selector slack',min(slacks),'min medium path slack',min(mids),'K',K,'Tmin',T,'J/T cap',JoverT)
# Large-G exact radical comparisons.
assert F(45,46)**2*1360>36**2
assert 1360**2>108**3
assert 680**3*2049>4*(5*108)**4
assert 680*25>30**2
assert 680**3*25>4*2**4
assert 680**2>6**3
# Text's simpler safe bound for all medium G<2m also suffices.
assert 2**17>108*5*(2*27-1)
print('PASS independent corrected integer guard checks, no tensor rank computation.')
