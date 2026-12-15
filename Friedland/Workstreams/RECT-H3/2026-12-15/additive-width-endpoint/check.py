"""Exact finite arithmetic gates for additive-width two-block transfer."""
from fractions import Fraction
from math import floor
ct=0
for alpha in range(64,345):
    a=alpha+1
    p=(alpha+7)//8
    for b in [a+136,a+137,2*a,4*a+141,10**30+alpha]:
        if b<a+136: continue
        L=a+b-2;E=2*L-alpha;r=a*b-E
        assert (alpha-2)*(alpha-1)>3*p*p
        for e in (p,p+1):
            for ep in (p,p+1):
                v=L*e//alpha
                vp=(L*ep+alpha-1)//alpha
                n=2*v-e;np=2*vp-ep;h=vp-ep;g=alpha-4
                assert v>=2*e+17 and vp>=2*ep+17
                assert n+np+1<=b
                assert all((g-k)*(16-k)+k*h>=2*alpha for k in range(min(g,16)+1))
                ct+=1
print('additive width:',ct,'exact allocation and codimension profiles PASS')
