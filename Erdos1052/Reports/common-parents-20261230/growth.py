"""Rational checks for late exposure of a new split prime. No floating point."""
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import isqrt,prod
from pathlib import Path
assert __debug__
Q=10**14
@lru_cache(None)
def bounds(x):
    assert x>1
    y=(x-1)/(x+1)
    low=2*sum(y**(2*i+1)/(2*i+1) for i in range(32))
    return low,low+2*y**65/(65*(1-y*y))
def high(x):return bounds(x)[1]
def w(t):return high(F(t+1,t))
def tail(t):return high(F(t+1,t-1))
goal=bounds(F(2))[0]-F(1,2**50)
assert goal>F(69314718055990,Q)
def prime(p):return p>1 and all(p%k for k in range(2,isqrt(p)+1))
tracked=[(7,1),(13,1),(5,2),(31,1),(61,1),(127,1),(103,1),(11,2),(181,1),(19,2),(487,1)]
assert all(prime(p) for p,e in tracked) and len(set(p for p,e in tracked))==len(tracked)
for v,p,r in [(55,5,11),(205,5,41),(259,7,37),(247,13,19),(973,7,139),(253,11,23),(1015,5,7),(2047,23,89)]:
    assert v%p==v%r==0 and p!=r and prime(p) and prime(r)
assert F(2,2**13-2)*F(4,3)<F(327,10**6)
alpha=F(319,100)
worst=(F(0),())
for flags in product([0,1],repeat=len(tracked)):
    a,b,c,d,e,f,g,h,i,j,l=flags
    rest181=max(w(181)+(tail(361) if j else tail(1447)) if i else 0,tail(337))
    rest103=max(w(103)+tail(823) if g else 0,rest181)
    first=0 if not a else w(7)+max(tail(97),w(13)+max(rest103,w(25)+tail(199) if c else 0) if b else 0)
    rest487=max(w(487)+tail(3895) if l else 0,tail(853))
    sec=0 if not d else w(31)+max(tail(433),w(61)+max(tail(121) if h else 0,rest487) if e else 0)
    third=0 if not f else w(127)+tail(1777)
    density=F(1,2)*prod(F(p-2,p-1) for (p,_),v in zip(tracked,flags) if v)
    upper=first+sec+third+F(327,10**6)+density*high(alpha)
    worst=max(worst,(upper,flags))
assert worst[0]<goal
print('i alpha floor(10^14 times lower bound on margin)')
print(1,alpha,(goal-worst[0])*Q//1,'cases',2**len(tracked),'worst',*worst[1])
alpha_by_size={1:'2',5:'1.6',10:'1.45',20:'1.32',25:'1.27',30:'1.23',40:'1.16',50:'1.1'}
done=set()
for line in Path('growth.log').read_text().splitlines():
    t=line.split()
    if t[0]=='groups':continue
    assert t[0]=='Qlog' and t[-1]=='certified'
    s=int(t[t.index('<=')+1])
    z=F(alpha_by_size[s]);done.add(s)
    assert high(z)<=F(int(t[1]),Q)
    margin=goal-F(int(t[t.index('maxUpper')+1]),Q)
    assert margin>0
    print(s+1,z,margin*Q//1)
assert done==set(alpha_by_size)
large={80:'1.04',90:'1.026',100:'1.013',110:'1.001',111:'1.000015'}
done=set()
for line in Path('cover.log').read_text().splitlines()[1:]:
    t=line.split()
    s=int(t[2])
    if s not in large:continue
    z=F(large[s]);done.add(s)
    margin=goal-F(int(t[t.index('maxUpper')+1]),Q)-high(z)/2
    assert margin>0
    print(s+1,z,margin*Q//1)
assert done==set(large)
