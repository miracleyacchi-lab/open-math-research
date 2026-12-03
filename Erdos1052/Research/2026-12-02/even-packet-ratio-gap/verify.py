#!/usr/bin/env python3
"""Independent unlabeled-tree dynamic program. No imports from audit.py."""
import json,sys
from itertools import combinations_with_replacement
from functools import lru_cache
from math import prod,gcd
from collections import defaultdict

SMALL=(3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)

def solve(b,H):
    K=b+2; Q=5**K; modulus=3*Q; trees=defaultdict(list); data={}
    # Every tuple is (h,t,canonical children); children weights sum exactly.
    def multisets(weight, eligible):
        def rec(rem,start,items):
            if rem==0:
                yield tuple(items);return
            for i in range(start,len(eligible)):
                w,key=eligible[i]
                if w>rem:break
                yield from rec(rem-w,i,items+[key])
        yield from rec(weight,0,[])
    def merge(cs):
        used=set()
        for c in cs:
            S=data[c][2]
            if used.intersection(S):return None
            used.update(S)
        return used
    def root_ok(p):
        if p is None:return True
        n=p-1
        while n%2==0:n//=2
        z=pow(5,n,p);v=0
        while z!=1 and v<=b.bit_length():z=z*z%p;v+=1
        return z==1 and v==b.bit_length()
    for w in range(1,H+1):
        pool=[(j,key) for j in range(1,w) for key in trees[j]]
        for h in range(1,w+1):
            for cs in multisets(w-h,pool):
                used=merge(cs)
                if used is None:continue
                # For a large exponent, 5^t mod 3*5^K is fixed by parity.
                for t in range(K+2):
                    residue=(2**h*pow(5,t,modulus)*prod(data[c][0] for c in cs)-1)%modulus
                    exact=None
                    if t<K and all(data[c][1] is not None for c in cs):
                        exact=2**h*5**t*prod(data[c][1] for c in cs)-1
                    if residue%3==0 and exact!=3:continue
                    if exact is not None:
                        if exact<3 or exact==5 or exact in used:continue
                        if any(exact>p and exact%p==0 for p in SMALL):continue
                    key=(h,t,tuple(sorted(cs)))
                    assert key not in data
                    data[key]=(residue,exact,frozenset(used|({exact} if exact is not None else set())))
                    trees[w].append(key)
    pool=[(w,k) for w in range(1,H+1) for k in trees[w] if k[0]==1 and root_ok(data[k][1])]
    actual={};checked=0
    for cs in multisets(H,pool):
        used=merge(cs)
        if used is None:continue
        checked+=1
        v=prod(data[c][0] for c in cs)%Q
        if v in (1+5**b,(1-5**b)%Q):
            sign=1 if v==1+5**b else -1
            actual[sign,tuple(sorted(cs))]=sorted(used)
    return actual,{'trees_by_weight':[len(trees[w]) for w in range(1,H+1)],'forests_checked':checked}

def freeze(x):return tuple(map(freeze,x)) if isinstance(x,list) else x
if __name__=='__main__':
    rows=[]
    for r in json.load(open(sys.argv[1] if len(sys.argv)>1 else 'result.json'))['rows']:
        b,H=r['b'],r['H'];actual,counts=solve(b,H)
        expected={(s['sign'],freeze(s['forest'])):s['known'] for s in r['canonical_survivors']}
        # This verifier rejects all proper prime divisors <=97, including
        # divisors >sqrt(p), so it can only strengthen the relaxed audit.
        # In the four tested rows the surviving sets coincide exactly.
        assert actual==expected,(b,H,actual,expected)
        assert H!=5 or not actual
        assert H!=6 or all(19 in S for (s,f),S in actual.items() if s==1)
        rows.append(dict(b=b,H=H,canonical_survivors=len(actual),**counts))
    print(json.dumps({'status':'INDEPENDENT_UNLABELED_PACKET_AUDIT_ACCEPTED','rows':rows},sort_keys=True,indent=2))
