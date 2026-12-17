"""Exact checks of the finite parts of the cross-discriminant exclusion proof.
The bounds and completeness argument are given in the accompanying proof.
"""
from math import isqrt
from fractions import Fraction as F
from time import monotonic

def t(x,i):
    a,b=0,1
    for _ in range(1,i): a,b=b,(x-2)*b-a+1
    return b

def N(x,i):
    k=2*t(x,i)-1
    return x*k*(k+1)

def square(x):
    return isqrt(x)**2==x

def cbrt(x):
    a=1<<((x.bit_length()+2)//3)
    while True:
        b=(2*a+x//(a*a))//3
        if b>=a:break
        a=b
    assert a**3<=x<(a+1)**3
    return a

start=monotonic()
rows=[]
for p in range(5,12):
    for q in range(4,p):
        if not square(q*(p-4)):continue
        s2=p*(p-4);m=isqrt(p**4//s2);X0=131 if p==5 else 4*p-5
        a=isqrt(10**6*s2);lo=F(a,1000);hi=lo+F(1,1000)
        C=p*p+4*p+16+(p-4)*(p-q)
        lower=2*(p*p-m*hi)*X0+C-m*m
        upper=2*(p*p-(m+1)*lo)*X0+C-(m+1)**2+2*(m+1)*lo/X0
        assert lower>0 and upper<0 and p*p-m*hi>0 and p*p-(m+1)*lo<0
        rows.append((p,q,m,X0,str(lower),str(upper)))
assert [(p,q) for p,q,*_ in rows]==[(5,4),(8,4),(9,5),(10,6),(11,7)]
print('First orientation small parameter interval certificates:',rows,flush=True)
assert 4*(2*t(5,4)-1)+1>=131 # actual X0 is checked separately below
assert 2*(2*t(5,4)-1)+1==131
for i in (2,3):
    n=N(5,i)
    assert n%4 or not square(1+4*(n//4))
print('First orientation exceptional indices 2,3: PASS',flush=True)

# Second orientation, q=5,...,9: rational certificate for the limiting interval.
for q in range(5,10):
    s2=q*(q-4);m=isqrt(q**4//s2)
    assert (3*q*q-1)**2>9*m*m*s2
    assert (m+1)**2*s2>q**4
    assert q*q+4*q+16-m*m>=-60
    assert m*m<36*s2
    assert q*q+4*q+16-(m+1)**2<0
for p in range(6,8):
    for q in range(5,p):assert not square(p*(q-4))
print('Second orientation small q interval certificates: PASS',flush=True)

small=balanced=0
for q in range(5,10):
    for p in range(q+1,400):
        if not square(p*(q-4)):continue
        small+=1;n=N(p,2)
        if n%q:continue
        y=isqrt(1+4*(n//q))
        if y*y!=1+4*(n//q):continue
        l=(y-1)//2
        if l<=2*p-3 or l%2==0:continue
        balanced+=1
        a,b=0,1;j=1
        while 2*b-1<l:a,b=b,(q-2)*b-a+1;j+=1
        assert 2*b-1!=l,('collision',p,q,2,j)
print('Second orientation q=5..9, i=2, p<400:',dict(square_parameter_candidates=small,balanced=balanced,hits=0),flush=True)

assert 7500**3<650000**2
count=balanced=square_cases=0
for q in range(10,650000):
    t3=(q-1)*(q-2);t4=(q-2)*t3-(q-1)+1
    for j,tj in [(3,t3),(4,t4)]:
        l=2*tj-1;n=q*l*(l+1);count+=1
        p=cbrt(n//4)+1
        if p>q and p*(2*p-3)*(2*p-2)==n:
            balanced+=1
            if square(p*(q-4)):
                square_cases+=1
                raise AssertionError(('collision',p,q,2,j))
print('Second orientation q=10..649999, i=2, j=3,4:',dict(rows=count,balanced=balanced,square_parameter_collisions=square_cases),flush=True)
print('ALL PASS',round(monotonic()-start,3),'seconds',flush=True)
