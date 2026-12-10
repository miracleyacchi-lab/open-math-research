from itertools import product
from math import prod, isqrt, gcd, lcm
from collections import Counter
import json

def eligible(a):
    # a is the exponent vector of a divisor over the primes 3,5,other primes
    return len(a)>=3 and a[0]>=3 and a[1]>=2 and sum(x>0 for x in a)%2==1

def count_profiles():
    c=Counter()
    for j,l in product(range(0,9),repeat=2):
      for rank in range(0,4):
       for v in product(range(1,5),repeat=rank):
        es=(j,l)+v;T=prod(e+1 for e in es)
        # Count relaxed pure-index candidates by the distinct reduced scale
        # d/rad(d), plus independently count odd radical sign candidates.
        groups=set();odd=0
        for a in product(*(range(e+1) for e in es)):
            if eligible(a):
                groups.add(tuple(max(0,x-1) for x in a));odd+=1
        O=(prod(e+1 for e in v)-prod(1-e for e in v))//2
        N=max(0,j-2)*max(0,l-1)
        cap=N*min(O,prod(v))
        assert len(groups)<=cap and odd==N*O
        W=T-cap
        assert W>=1
        if groups:
            assert W>=23
        if W<=22:assert T==W
        if T>W:
            x=j+1;y=l+1;z=prod(e+1 for e in v);s=z-1
            assert x>=4 and y>=3 and s>=1
            assert W>=x*y+s*(2*x+3*y-6)
            assert 2*(2*x+3*y-6)>=0 and 4*(2*x+3*y-6)>=5*x+8*y
            assert 64*(T-W)**2<W**3
        c['divisor_profiles']+=1
        c['eligible_divisors']+=odd
        c['pure_scale_groups']+=len(groups)
        c['nontrivial_bound']+=T>W
    # Direct bound for larger exponent vectors without enumerating divisors.
    for x,y,s in product(range(4,55),range(3,55),range(1,55)):
        w=x*y+s*(2*x+3*y-6);T=x*y*(s+1)
        assert 4*(2*x+3*y-6)>=5*x+8*y
        assert 64*(T-w)**2<w**3
        c['integer_AMGM']+=1
    return c

def path_controls():
    c=Counter()
    for k in range(3,10):
      b=2**k;F=2**b+1
      for z in range(1,31,2):
        m=b*45*z;J=2*b-1
        assert m-b>0 and 2*b-2<m-3
        assert (1+pow(2,J,F)*(pow(2,m,F)-1))%F==0
        c['source_collision']+=1
        # Independent exact integer identity, rather than a modular power.
        assert (1+(1<<J)*((1<<m)-1))%F==0
        c['integer_collision']+=1
        for h in range(10,2*b-1,2):
            t=m+h+1
            assert m+11<=t<=m+2*b-1
            if gcd(t,m)>1:c['second_leaf_composite']+=1
            c['second_leaf_candidates']+=1
    return c

def order(p,q):
    x=p%q;d=1
    while x!=1:x=x*p%q;d+=1
    return d

def val(n,q):
    k=0
    while n%q==0:n//=q;k+=1
    return k

def direct_controls():
    c=Counter()
    for q in (3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
      o=order(2,q)
      if o%2:continue
      half=o//2
      for t in range(1,20,2):
        a=half*t
        b=a&-a;u=a//b;d0=half//b
        ds=[d for d in range(1,u+1,2) if u%d==0]
        packet={}
        for d in ds:
            w=val((1<<(b*d))+1,q)-sum(v for j,v in packet.items() if d%j==0)
            assert w>=0
            packet[d]=w
        actual=[d for d,v in packet.items() if v]
        expect=[d0*q**j for j in range(val(u,q)+1)]
        assert actual==expect
        c['direct_packet_profiles']+=1
    return c

if __name__=='__main__':
    c=count_profiles()+path_controls()+direct_controls()
    print(json.dumps(dict(sorted(c.items())),sort_keys=True));print('PASS')
