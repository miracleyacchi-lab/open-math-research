#!/usr/bin/env python3
"""Check every first-layer candidate using exact Python big integers."""
from math import isqrt,lcm
import sys

def factors(n):
    p=2; out=[]
    while p*p<=n:
        if n%p==0:
            out.append(p)
            while n%p==0:n//=p
        p+=1 if p==2 else 2
    if n>1:out.append(n)
    return out

def v2(n):return (n&-n).bit_length()-1

def main(path):
    rows=[tuple(map(int,s.split())) for s in open(path) if s.strip()]
    assert len(rows)==26 and len(set(q for q,_,_,_ in rows))==26
    checked=survivors=0
    for q,o2,o5,L in rows:
        assert 7<=q<=10**8 and q%6==1 and factors(q)==[q]
        for a,o in ((2,o2),(5,o5)):
            assert (q-1)%o==0 and pow(a,o,q)==1
            assert all(pow(a,o//r,q)!=1 for r in factors(o))
        assert v2(o2)<=1 and v2(q-1)>=2+max(1,v2(o5))
        assert L==lcm(2,o5) and 2*L*L<q
        local=0
        for w in range(L,isqrt((q-1)//2)+1,L):
            # Necessary even-w and 5^q=-1 conditions imply 2^q=1 modulo p.
            # Every composite candidate is retained unless this congruence fails.
            p=2*5**w-1
            checked+=1;local+=1
            if pow(2,q,p)==1:
                survivors+=1
                print('unexcluded',q,w)
        print('q',q,'tested',local)
    print('first_layer_candidates',len(rows),'mixed_w_tests',checked,'survivors',survivors)
    assert (checked,survivors)==(122,0)
    print('PASS')
if __name__=='__main__':main(sys.argv[1])
