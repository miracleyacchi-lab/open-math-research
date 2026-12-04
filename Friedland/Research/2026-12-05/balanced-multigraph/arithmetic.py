"""Reproducible integer checks; not evidence for universal existence on their own."""
from itertools import product
n=0
for h,D,e,s in product(range(2,31),range(1,25),range(1,25),range(1,13)):
    if s>D*e:continue
    for L in {1,min(h*s,h*D,h*e),h*s}:
        ok=(L+D-1)//D+(L+e-1)//e<=h
        assert ok==any(L<=D*t and L<=e*(h-t) for t in range(1,h))
        n+=1
print('allocation equivalence',n)
n=0
for t in range(2,102):
    for u in range(1,101):
        s=(t+1)*u+1;h=2*t;D=2*s;e=2*s+u+1;p0=e-t;q0=D
        p=p0+t*e;q=q0+t*D
        n0=D*(e-p0)+e*(D-q0)
        assert n0==h*s and n0<=min(D*t,e*(h-t)) and h<min(D,e) and n0>max(D,e)
        assert s<=min(p0,q0) and p%s==q%s==0
        a=h+2;b=D*p//s;c=e*q//s;r=p*q//s
        assert c==b+2*t and r*(a+b+c-2)==a*b*c and a<=b<=c<=(a-1)*(b-1)
        n+=1
print('unbounded family identities',n)
