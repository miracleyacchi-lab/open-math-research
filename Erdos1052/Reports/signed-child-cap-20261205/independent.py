"""Independent rational log summation and integer divisibility scan."""
from fractions import Fraction as R
from math import isqrt,prod
import json
M=2**52
PAIRS=[(1311617541182581538,564882928145201079),(3086630039907612845,1329339201633350533),(126936659262309808645,54668643504426676182)]

def series(x):
    z=(x-1)/(x+1);r=z*z;power=z;u=R(0)
    for j in range(64):
        u+=2*power/(2*j+1);power*=r
    return u,u+2*power/(129*(1-r))
L=series(R(2));A=series(R(5,4))
alpha=(2+A[0]/L[1],2+A[1]/L[0])
cutoffs={};counts=[0]*len(PAIRS)
for j in range(3,10001,2):
    if j%5==0:continue
    k=(2*j).bit_length()-1
    v=series(R(2*j,2**k))
    mu=(k+v[0]/L[1],k+v[1]/L[0])
    for i,(p,q) in enumerate(PAIRS):
        lo,hi=q*mu[0],q*mu[1]
        t=lo.numerator//lo.denominator
        d=min(lo-t,t+1-hi)
        error=M*max(abs(q*alpha[0]-p),abs(q*alpha[1]-p))
        if d-error>R(1,100):break
    else:raise AssertionError(j)
    counts[i]+=1
    s=13
    while R(100*q,2**((s-7)//2))>=1:s+=2
    cutoffs[j]=s
hits=[]
for s in range(7,max(cutoffs.values()),2):
    for eps in (-1,1):
        Q=2**s+eps*2**((s+1)//2)+1
        b=0
        while Q%(5**(b+1))==0:b+=1
        p=Q//5**b
        for z in range(b,s+1):
            j,rem=divmod(Q+5**b,2*5**z)
            if rem==0 and 1<j<=10000 and j%2 and j%5:
                assert s<cutoffs[j]
                hits.append(dict(s=s,a=2*s,eps=eps,b=b,p=p,J=j,w=z-b))
# Complete ordinary binary closure for every hit, by trial division only.
def fac(n):
    d=2;out=[]
    while d*d<=n:
        while n%d==0:out.append(d);n//=d
        d=3 if d==2 else d+2
    if n>1:out.append(n)
    return out
closures=[]
for a in sorted({x['a'] for x in hits}):
    P=set();collision=[];w=0
    todo=fac(2**a+1)
    while todo:
        q=todo.pop()
        if q==2:continue
        if q==5:w+=1;continue
        if q in P:collision.append(q);continue
        P.add(q);todo.extend(fac(q+1))
    closures.append(dict(a=a,labels=sorted(P),collision=sorted(collision),X=w))
assert counts==[3909,89,1]
# For a=18, X=3, Y=6; odd/2mod4 e conflict with 3 or 7,13;
# 4mod8 e consumes all Y in the base tree, yet e>4 demands more roots.
assert 2**6<5**3<2**7
# For a=22, X=4, Y=9. Exact full-D5 upper caps in the two
# nonoverlap parity branches, compared to the required abundance.
assert 2**9<5**4<2**10
L=R(1024,625)*R(5**41,5**41+1)
capodd=R(4,3)*prod(R(p+1,p) for p in range(31,68,6))
capfour=R(320,313)*R(4,3)*R(12,11)**2
assert capodd==R(211681280,136550757) and capfour==R(61440,37873)
assert capodd<L and capfour<L
# Low-w, sole-child-r root in e=2 mod 4. All composite witnesses exact.
assert 289==17**2 and 469==7*67 and 589==19*31
assert pow(5,27,109)==1 and pow(5,114,229)==1
print(json.dumps(dict(five_caps=[str(capodd),str(capfour)],certified_J=len(cutoffs),counts=counts,max_cutoff=max(cutoffs.values()),hits=hits,closures=closures),sort_keys=True,indent=2))
