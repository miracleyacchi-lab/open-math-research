#!/usr/bin/env python3
"""Independent checks: reverse modular traversal and exact divisor certificates."""
import json, math, sys
from collections import Counter

def prime_divisors(n):
    p=2
    while p*p<=n:
        if n%p==0:
            yield p
            while n%p==0:n//=p
        p+=1
    if n>1:yield n

def isprime_small(n):
    return n>=2 and all(n%d for d in range(2,math.isqrt(n)+1))

def verify_period(c):
    D,r,P=c['D'],c['r'],c['period'];M=D*r
    assert D>1 and D%2==1 and r>1 and r%2==1
    assert pow(2,P,M)==1
    assert all(pow(2,P//p,M)!=1 for p in prime_divisors(P))
    # Independently traverse the period in the opposite direction.
    a=1;inv=(M+1)//2;bad=[]
    for j in range(P):
        R=D-a%D
        assert R<D
        if R%2==1 and (a+R)//D%r==0:
            bad.append((-j)%P)
        a=a*inv%M
    assert a==1
    bad.sort();assert bad
    gaps=[v-u for u,v in zip(bad,bad[1:]+[bad[0]+P])]
    assert (len(bad),bad[0],bad[-1],max(gaps))==(c['bad_count'],c['first_bad'],c['last_bad'],c['max_gap'])
    return P,len(bad)

def strip(p,b):
    k=0
    while p%b==0:p//=b;k+=1
    return p,k

def forced_chain(B,q):
    x=1<<B;Q=1
    for _ in range((q-1)//2):Q=x*x*Q-x+1
    assert (x+1)*Q==x**q+1
    p,cost=strip(Q,5);nodes=[];totalh=0
    while p>1:
        nodes.append(p);z,h=strip(p+1,2);p,t=strip(z,5)
        totalh+=h;cost+=t
    return nodes,cost

def main(path):
    data=json.load(open(path));stats=Counter();Wmax=data['max_W']
    for b in data['bases']:
        B=b['B'];C=(1<<B)+1;certs=b['certificates']
        assert len(certs)==Wmax+1
        for T,c in enumerate(certs):
            assert c['D']==C*5**T
            p,z=verify_period(c);stats['periods']+=1;stats['period_residues']+=p;stats['forbidden_residues']+=z
        for W,cap in enumerate(b['caps']):
            cs=certs[:W+1];K=max((c['D']*max(2,c['r'])).bit_length() for c in cs)
            E=K+sum(c['max_gap']-1 for c in cs)
            assert cap==dict(W=W,K=K,E_cap=E,q_cap=E//B)
            stats['caps']+=1
        cases=b['cases'];assert [z['q'] for z in cases]==list(range(3,b['caps'][-1]['q_cap']+1,2))
        for c in cases:
            chain,w=forced_chain(B,c['q']);assert w==c['cost'];s=c['status'];stats[s]+=1
            if s=='empty':assert not chain
            elif s=='over_budget':assert w>Wmax
            elif s=='composite':
                assert w<=Wmax and c['p'] in chain and 1<c['divisor']<c['p'] and c['p']%c['divisor']==0
            elif s=='prime_chain':
                assert w<=Wmax and c['chain']==chain and all(isprime_small(p) and p not in (2,5) for p in chain)
            else:raise AssertionError('unresolved finite case')
            stats['chain_vertices_checked']+=len(chain);stats['cases']+=1
    print(json.dumps(dict(status='INDEPENDENT_PERIODIC_BINARY_QUOTIENT_ACCEPTED',**stats),sort_keys=True,indent=2))
if __name__=='__main__':main(sys.argv[1])
