from fractions import Fraction as F
from math import prod
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'extensions-20270101'))
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'general-cut-20270101'))
from extensions import factors
from search import solve
assert __debug__
def v(x):return (x&-x).bit_length()-1
def sig(p):
    t=pow(2,(p-1)>>v(p-1),p)
    k=-1
    while t!=1:t=t*t%p;k+=1
    return k
sol=[]
for b in range(1,8):
    ans,nodes=solve(2**b)
    for n in ans:
        f=sum(1 for p,e in factors(n) if p>2 and (2**b+1)%p)
        if f<=2:sol.append((n,b,f))
print(sol,flush=True)
assert sorted(sol)==[(6,1,0),(60,2,1),(90,1,1),(87360,6,2)]
for b in range(8,128):
    y=2**b+1
    f=dict(factors(y))
    L=(b+2-2*len(f))//2
    assert L>=2
    p=next(p for p in (3,5,7,11,13,17,19,23,29,31,37) if p not in f)
    R=F(y,y-1)*prod(F(q**e+1,q**e) for q,e in f.items())*F(p+1,p)*F(2**L,2**L-1)
    assert R<2,(b,R)
print('8..127 passed',flush=True)
ps=(3,5,7,11,13,17,19,23,29,31,37)
assert prod(ps)>=32**(len(ps)-4)
for k in range(3):
    M=4 if k==1 else 8
    c=2 if k==0 else 1
    for r in (0,)+ps:
        nu=[1+int(p!=r and (sig(p)!=k if k<2 else sig(p)<2)) for p in ps]
        density=F(c,M)*prod(F(p-h,p) for p,h in zip(ps,nu))
        errors=c*prod(h+1 for h in nu)
        assert density<F(47,1000) and errors<=120000
assert sum(F(2,3**(2*i+1)*(2*i+1)) for i in range(5))>F(693,1000)
assert sum(F(231,100)**i/prod(range(1,i+1)) for i in range(12))>10
X=10**8
T=10**9
bound=F(498,1000)+F(47,1000)*F(231,100)+F(120000,X)+F(2,10000)+F(2,X)+F(1,2**128)+F(2*10**9+1,29*T)
assert bound<F(693,1000)
print('tail passed',bound,float(bound))
for k in (1,2):
    nu=[1+int(sig(p)!=k if k<2 else sig(p)<2) for p in ps]
    assert prod(F(p-z,p) for p,z in zip(ps,nu))/(4 if k==1 else 8)<F(24,1000)
    assert prod(z+1 for z in nu)<=120000
special=bound+F(43,1000)-F(23,1000)*F(231,100)+F(1,X)
assert special<F(693,1000)
print('three exceptional passed',special,float(special))
