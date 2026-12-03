#!/usr/bin/env python3
"""Independent exact verifier: bitset compositions, triangular packet products,
integer rational brackets; not a proof by enumeration of the universal lemmas."""
import json,sys
from math import gcd,lcm,prod
from fractions import Fraction as F
from collections import Counter


def divisors(n):
    return [i for i in range(1,n+1) if n%i==0]


def packet_table(B,n):
    a={}
    for d in range(1,n+1,2):
        v=B**d+1
        for f in divisors(d)[:-1]:
            v,r=divmod(v,a[f]);assert not r
        a[d]=v
    return a


def bits_partition(p,b,N):
    y=[];r=[1]
    for i in range(N+1):
        n=p**i;j=0
        while n>=b:n//=b;j+=1
        y.append(j)
    for i in range(1,N+1):
        # bit k means a composition of i with k parts and no carries.
        value=0
        for j in range(1,i+1):
            if y[j]+y[i-j]==y[i]:value|=r[i-j]<<1
        assert value&2
        r.append(value)
    # Direct enumeration of all ordered compositions in small cases.
    count=0
    for i in range(1,min(N,16)+1):
        value=0
        for mask in range(1<<(i-1)):
            last=0;pieces=[]
            for j in range(1,i):
                if mask>>(j-1)&1:pieces.append(j-last);last=j
            pieces.append(i-last)
            if sum(y[j] for j in pieces)==y[i]:value|=1<<len(pieces)
            count+=1
        assert value==r[i]
    return y,r,count


def run(data):
    cnt=Counter();N=len(data['table'])
    y,r,c=bits_partition(5,2,N);z,s,d=bits_partition(2,5,y[-1]+1)
    cnt['ordered_compositions']=c+d
    for row in data['table']:
        X=row['X'];Y=y[X];Z=Y+1
        assert row['Y']==Y and z[Z]==X
        assert row['R2']==r[X].bit_length()-1 and row['R5']==s[Z].bit_length()-1
        for name,rr,n,ff in [('binary_partition','R2',X,y),('five_partition','R5',Z,z)]:
            w=row[name];assert all(v>=1 for v in w) and sum(w)==n and len(w)==row[rr]
            assert sum(ff[j] for j in w)==ff[n]
        cnt['DP_rows']+=1
        # Direct integer tests for the tight power threshold, both sources.
        P=5**X;Q=2**Y
        assert Q<P<2*Q
        assert P*(2*Q)<=2*Q*(2*Q-1) # T2*x/(x-1)<=2
        assert 2**Z*5**(X+1)<=2*5**X*(5**(X+1)-1)
        for w in range(1,X+1):
            A=5**w;B=2**(y[w]+1)
            assert (B-A)*2**(Y+1)>=B
            cnt['binary_lower_margin']+=1
        for w in range(1,Z+1):
            A=2**w;B=5**(z[w]+1)
            assert (B-A)*5**(X+1)>=B
            cnt['five_lower_margin']+=1
        # Signed half refinement: m>=Y+1 ensures U stays in [1,2).
        # At the smallest m it suffices to compare the largest plus correction.
        for m in range(Y+1,Y+6):
            g=2*m+1
            minus=2**g-2**(m+1)+1;plus=2**g+2**(m+1)+1
            assert (2**(Y+1)-1)*2**g < 2**(Y+1)*minus
            assert P*plus < (2**(Y+1))*2**g
            assert plus*minus==2**(2*g)+1
            cnt['signed_half_brackets']+=1
    # Use triangular integer division, not Mobius powers, to verify the
    # coprime block identities with composite g as well as prime powers.
    for B in (2,4,5,25):
        a=packet_table(B,121)
        for g in range(3,32,2):
            c=packet_table(B**g,121//g)
            for d,G in c.items():
                if gcd(d,g)!=1:continue
                assert G==prod(a[d*j] for j in divisors(g))
                # Number of coprime integers <=d is phi(d).
                D=(B**g)**sum(gcd(j,d)==1 for j in range(1,d+1));x=B**g
                assert (x-1)*D < x*G and (x-1)*G < x*D
                cnt['coprime_block_identities']+=1
    for x in range(4,10001):
        # Numerator polynomial of the pure-negative prime-power leaf forcing.
        assert (2*x-3)*(x+1)>0
        assert (1+F(1,x))*(1-F(1,3*x))>1+F(1,x**3)
        cnt['pure_leaf_regressions']+=1
    for q in (5,7,11,13,17,19,23,31,101,103):
        for m in range(1,101):
            E=sum(pow(q,j,3)==1 for j in range(1,m))
            assert E==(m-1 if q%3==1 else (m-1)//2)
            cnt['residual_count_checks']+=1
    assert data['table'][16]['X']==17 and data['table'][16]['R2']==2 and y[17]==39
    assert 2*(2*y[17]+1)**2==12482
    for row in data['examples']:
        assert row['binary_lcm']==lcm(*range(1,row['Y']+1)) and row['five_lcm']==lcm(*range(1,row['X']+1))
    return dict(status='INDEPENDENT_GROUP_NO_CARRY_ACCEPTED',counts=cnt,conditional_X17_multi_prime_a_cap=12482)

if __name__=='__main__':print(json.dumps(run(json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))),indent=2,sort_keys=True))
