"""Close the five reported prefixes with f=0 by integer arithmetic alone.
Overcount: primality of the produced heads, maximality and interior terms can be ignored.
"""
from fractions import Fraction as F
from pathlib import Path
from math import gcd,prod
from collections import Counter
def v2(t):return (t&-t).bit_length()-1
def support(m):
    p=3
    while p*p<=m:
        if m%p==0:
            yield p
            while m%p==0:m//=p
        p+=2
    if m>1:yield m
def reverse(p,lo,T):
    e=1
    y=p
    while 2*y<=2+e*(p+1)*T:
        x=y
        while x>=lo and x%2:
            if x<=T:yield x,y
            x=(x+1)//2
        y*=p
        e+=1
def go(R,lo,ps):
    A,V=R.numerator,R.denominator
    s=len(ps)
    h=v2(A)
    U=A>>h
    rest=U
    for p in ps:
        assert rest%p==0
        while rest%p==0:rest//=p
    assert rest==1
    stats['calls']+=1
    if not s:
        assert h<=1 or V!=1+(1<<(h-1))
        return
    g=2*V-A
    assert g>0
    M=1<<max(h+s-1,1)
    while M*g<=A:M*=2
    T=(4*s*V*M-1)//(M*g-A)+1
    for p in ps:
        for x,y in reverse(p,lo,T):
            stats['proposed']+=1
            # A new prime in odd(x+1) after removing V and all ps is impossible.
            m=(x+1)>>v2(x+1)
            m//=gcd(m,V)
            for q in ps:
                while m%q==0:m//=q
            if m!=1:
                stats['support rejects']+=1
                if x==3**32:stats['bad32']+=1
                continue
            R2=R*F(((y-1)//(x-1))*(x+1),y)
            if R2>=2 or R2.numerator%p==0:continue
            go(R2,x+2,ps-{p})
assert __debug__ and (3**32+1)//2==926510094425921
closed=[]
for run in ('\n'+Path(__file__).with_name('frontier.log').read_text()).split('\nrun ')[1:]:
    cmd=run.splitlines()[0].split()
    key,b=cmd[0],int(cmd[3])
    line=run.strip().splitlines()[-1]
    if not line.startswith("UNRESOLVED support factorization 926510094425921 "):continue
    chains=[tuple(map(int,z.split('-'))) for z in line.split()[4:]]
    R=prod(F((x+1)*((y-1)//(x-1)),y) for x,y in chains)
    ps=set(support(R.numerator>>v2(R.numerator)))
    assert len(ps)==b-len(chains)
    stats=Counter()
    go(R,chains[-1][0]+2,ps)
    assert stats['bad32']
    print(key,'required primes',sorted(ps),'overcount',dict(stats),'no completion')
    closed.append(key)
assert sorted(closed)==['no3-13','no3-14','no3-15','no35-17','no35-19']
