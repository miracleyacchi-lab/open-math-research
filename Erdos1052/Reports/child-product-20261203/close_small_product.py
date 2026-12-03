#!/usr/bin/env python3
"""Certificate for full even-e class with nonbase direct-child product <=50000."""
import json
from math import prod

def vp5(n):
    assert n
    t=0
    while n%5==0:n//=5;t+=1
    return t

a=json.load(open('audit.json'));B=a['K'];rows={}
for bs,first in a['rows'].items():
    b=int(bs); Cmin=min(x[0] for x in first)
    assert Cmin*Cmin>B # at most one q, because child products disjoint
    results=[]
    for C,w,p,q,tree in first:
        q0=5**b+1
        assert q0*p<5**41+1 # there must be another nonbase root
        cap=max(vp5(q0*p-1),vp5(q0*p+1))
        # independently enumerate order modulo q (q proven prime in audit)
        o=next(i for i in range(1,q) if pow(5,i,q)==1)
        assert o>cap # next min-charge root cannot be a leaf
        Cnext=B//C
        assert Cnext<Cmin and cap<=b # next root cannot be first-layer
        pnext=2*5**cap*Cnext-1
        assert pnext<2*b*q*q+1 # next root cannot be any higher layer either
        results.append(dict(C=C,w=w,p=p,q=q,order5_mod_q=o,next_w_cap=cap,next_C_cap=Cnext,next_p_cap=pnext,min_higher_root=2*b*q*q+1))
    rows[bs]=results
print(json.dumps(dict(K=B,all_closed=True,number_of_first_roots=sum(map(len,rows.values())),cases=rows),sort_keys=True,indent=2))
