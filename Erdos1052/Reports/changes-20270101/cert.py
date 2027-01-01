"""Python 3. Exact arithmetic. Run with assertions enabled."""
from math import prod,gcd
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'extensions-20270101'))
from extensions import factors
from functools import lru_cache
from sympy import perfect_power
from collections import Counter
from sympy import factorint
from extensions import divisors
@lru_cache(None)
def groups(n):
    # pairwise coprime groups, primality not required
    g=tuple(int(p**e) for p,e in factorint(n,limit=1000).items())
    assert prod(g)==n
    if any(gcd(x,y)>1 for i,x in enumerate(g) for y in g[:i]):return (n,)
    return g
def free(A,B,lo,cap):
    ps=[]
    z=B
    for q in range(3,min(1000,cap+1),2):
        if z%q==0:
            ps.append(q)
            while z%q==0:z//=q
    if z>1:
        # no assumption about the prime factors above 1000
        for q in range(1001, min(cap+1, z)+1,2):
            if z%q==0:
                ps.append(q)
                while z%q==0:z//=q
                if z==1:break
    def gen(v,i):
        if i==len(ps):
            if v>lo:yield v-1
            return
        while v<=cap+1:
            yield from gen(v,i+1)
            v*=ps[i]
    for v in divisors(A):
        if not v%2 and v<=cap+1:yield from gen(v,0)
def h(x):return (x&-x).bit_length()-1
def red(A,B):
    g=gcd(A,B)
    return A//g,B//g
@lru_cache(None)
def pp(x):
    return x>1 and len(factors(x))==1
@lru_cache(None)
def root(q):
    r=perfect_power(q)
    return int(r[0]) if r else q
@lru_cache(None)
def split(d):
    # A proper coprime split certifies two distinct prime divisors.
    for p in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401):
        if d%p==0:
            while d%p==0:d//=p
            return d!=1
    return False
def powers(p,t,limit,lo):
    while t<=limit:
        if t>=lo:yield t
        t*=p
def finalpair(A,B,last,H):
    # required ratio A/B, 1<A/B<2
    if A<=B or A>=2*B or A%2 or not B%2:return
    D=A-B
    if D==1 and B>last and pp(B):yield (B,)
    if h(A)<2:return
    if h(A)>2*H:
        if split(B):return
        bases=[(root(B),B)]
    else:
        f=factors(B)
        if len(f)>2:return
        bases=[(p,p**e) for p,e in f]
    p,r=bases[0]
    cap=B*(A+1)
    for x in powers(p,r,cap,last+1):
        if x*D<=B:continue
        y,rem=divmod(B*(x+1),D*x-B)
        if not rem and y>last and y%2 and gcd(x,y)==1 and pp(x) and pp(y):
            yield tuple(sorted((x,y)))
def calc(core):
    C=prod(core)
    a,d=red(2*C,prod(x+1 for x in core))
    H=max([2]+[h(q+1) for q,e in factors(d) if q!=2])
    def emit(b,T):
        if gcd(C,prod(T))!=1:return
        assert a*2**b*prod(T)==d*(2**b+1)*prod(t+1 for t in T)
        assert all(pp(t) for t in T)
        total.add(C*2**b*prod(T))
        hits.add((tuple(core),b,T))
    for b in range(1,8*(8*d).bit_length()+1):
        stat['b']+=1
        A,B=red(a<<b,d*((1<<b)+1))
        if A==B:emit(b,());continue
        if A<=B or A>=2*B or A%2 or not B%2 or gcd(B,C)>1:continue
        for T in finalpair(A,B,1,H):emit(b,T)
        if h(A)<3:continue
        lo=max(3,B//(A-B)+1)
        cap=3*A//(A-B)
        if cap<lo:continue
        g=groups(B)
        if len(g)>3 or (len(g)>=3 and h(A)>3*H):continue
        if len(g)==3 and h(A)<=3*H:
            # refine if any group has more than one prime
            f=factors(B)
            if len(f)>3:continue
            xs=(x for p,e in f for x in powers(p,p**e,cap,lo))
        elif len(g)==2 and (h(A)>3*H or len(factors(B))==2):
            xs=set(x for G in g for x in powers(root(G),G,cap,lo))
            if h(A)<=2*H+(cap+1).bit_length():
                xs.update(free(A,B,lo,cap))
        else:xs=range(lo|1,cap+1,2)
        for x in xs:
            if A*x**3>B*(x+1)**3 or h(x+1)>h(A)-2 or gcd(C,x)>1:continue
            R,S=red(A*x,B*(x+1))
            if gcd(C*x,S)>1 or R*x*x>S*(x+1)**2:continue
            J=max(H,(x+2).bit_length())
            if h(R)>2*J:
                common=gcd(S,B)
                if 1<common<S and gcd(common,S//common)==1:continue
                if split(S):continue
            if not pp(x):continue
            stat['prefix']+=1
            for T in finalpair(R,S,x,J):
                if len(T)==2 and gcd(x,prod(T))==1:emit(b,(x,)+T)
known=[6,60,90,87360,146361946186458562560000]
total=set();hits=set();stat=Counter()
cores=set()
for n in known:
    T=[p**e for p,e in factors(n) if p!=2]
    for mask in range(1<<len(T)):cores.add(tuple(x for j,x in enumerate(T) if mask>>j&1))
for i,c in enumerate(sorted(cores,key=prod)):
    if i%200==0:print(i,c,stat,flush=True)
    calc(c)
print('cores',len(cores),stat,'numbers',sorted(total),'records',len(hits))
for n in sorted(total):
    assert prod(p**e+1 for p,e in factors(n))==2*n
expected=set()
for n in known:
    T=[p**e for p,e in factors(n) if p!=2]
    for c in cores:
        if set(c)<=set(T) and len(T)-len(c)<=3:
            expected.add((c,h(n),tuple(sorted(set(T)-set(c)))))
assert expected<=hits
print('expected',len(expected),'extra',hits-expected)
print('passed')

