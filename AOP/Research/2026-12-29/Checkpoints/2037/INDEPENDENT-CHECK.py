"""Independent exact scalar guards only; no tensor-rank evaluation."""
from fractions import Fraction as F
from math import ceil, floor
def least_power(base, needed):
    k=0
    while base**k<needed:k+=1
    return base**k
maxcolor=0
for q in range(1,23):
    values=[]
    for triples in range(q+1):
        binary=q-triples
        hi,lo=max(binary,triples),min(binary,triples)
        bases=(2,3) if binary==triples else ((2,) if binary>triples else (3,))
        for base in bases:
            cols=least_power(base,(hi+lo)//(lo+1)+1)*least_power(6//base,lo+1)
            # ceil(hi/(lo+1)) = (hi+lo)//(lo+1)
            values.append((cols,F(cols)*F(2,3)**triples))
    maxcolor=max(maxcolor,max(c for c,v in values))
    if q>=20:
        assert max(v for c,v in values)==32
        print('q',q,'normalized-color',max(v for c,v in values))
assert maxcolor<=108
print('maxcolor',maxcolor)
for m in (21,22,23):
    minimum=min(F(2**m,(m+1)**3),F(2**(m-1)*(3*m+2),(4*m+1)**3),
        F(2**(m-1)*(3*m+2)+3*2**(m-2)*(3*m-2),(5*m+1)**3),
        F(2**m,24000)*F(5*m,5*m+1)**3)
    assert minimum>84
    non_dom=F(2**m,48)*F(97,100)*F(22,100)**2*F(1000,1001)**3
    assert non_dom>1500
    sl=[None]*3
    for G in range(m,1000):
        z=G+1
        gs=((G+1)//2,(2*G+1)//3,(3*G+1)//4)
        # ceil(3G/4-1/2)=(3G+1)//4
        assert gs[2]==ceil(F(3*G,4)-F(1,2))
        goals=(max(36*G,27*G+2,4*G),max(18*(3*G+2),27*G+2,6*G),540*G)
        for j,g in enumerate(gs):
            actual_bound=F(2**(min(m,g)-1)) if G<2*m else F(2**(m-1)*(g-m+2),z)
            diff=actual_bound-goals[j]
            assert diff>0
            sl[j]=diff if sl[j] is None else min(sl[j],diff)
    # exact dominant product ratios and actual path factor, checked independently
    c=F(2**(m-3),m*(m-1))
    low=(F(3,32)*c*(m-1),F(4,25)*c,F(16,289)*c)
    mult=(F(2,9),F(5,36),F(3,8))
    for ii in range(3):
        assert low[ii]>34
        assert 2*m*low[ii]*mult[ii]>5*108
        assert 2*m*low[ii]>900
    short=F(64*2**(m-2),81*m*2047)
    assert short>9
    assert F(2**(m-1),32)>5*F(17*2047,16)
    assert 9*m>108 and 18*m>19**2 # sqrtP/z>19, in particular >16
    assert 9*m*(m+1)>16**2 # N/sqrt(P) lower, d_min<=z
    print('m',m,'uniform minimum',minimum,'slack h1 h2 medium',*sl,'short prod',short)
    K=m-1; N=2**K; T=F(N,32); jN=F(K,2**(K-1))
    jt=108*jN
    assert jt<F(1,128)
    assert T>=max(8192,4096,2*(26*547+2*(K+1)))
    assert F(N,800)>=547 and 2**(K-6)>=547
    assert F(2049,N)+17*jN<F(1,32)
    assert F(4097,N)+33*jN<F(1,32)
    assert F(4*(K-1),5*(K-1)+1)>F(79,100)
    assert F(79,100)-F(1,32)>F(3,4)>F(2,3)+F(2,N)
    assert T/8>=555 and N/8>=555
    assert jt<F(1,28) and T*(1-28*jt)>1
    assert F(2,3)+F(25*547+194*(K+1)+8,N)+F(3,2)*jN*(K+1)+F(10,64)<F(11,12)
    assert F(2,3)+F(25*271+72*(K+1)+8,N)+F(10,64)<F(11,12)
    assert F(2048+1,16)>128 and 2*535+128<2048 and 1110<=15*128
    print('K',K,'Tmin',T,'J/T max',jt,'high cap exact')
assert F(31,32)**2*1500>36**2
assert 1500**2>108**3
assert 1500**3*1001>4*540**4
assert 84*22>30**2 and 84**2>6**3 and 84**3*22>64
assert F(625,1024)<1
print('PASS independent exact scalar guards')
