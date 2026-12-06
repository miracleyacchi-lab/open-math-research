import sympy as s
from math import prod,lcm
from collections import Counter
import json
c=Counter()
for a,e in [(2,1),(6,1),(18,4)]:
    for beta,n in [(2,a),(5,e)]:
        roots=set(map(int,s.factorint(beta**n+1)))-{2,5}
        components={}
        for p in roots:
            pending=[p]; vertices=set(); leaves=set()
            while pending:
                v=pending.pop(); assert v not in vertices; vertices.add(v)
                children=set(map(int,s.factorint(v+1)))-{2,5}
                if not children: leaves.add(v)
                pending.extend(children)
            components[p]=(vertices,leaves)
        for M in range(1,401):
            indices=[int(s.n_order(beta,p))//2 for p in roots if min(components[p][1])<=M]
            g=lcm(n&-n,*indices)
            assert n%g==0 and n//g%2==1
            subroots=set(map(int,s.factorint(beta**g+1)))-{2,5}
            assert subroots<=roots
            assert all(min(components[p][1])>M for p in roots-subroots)
            assert all(p in subroots for p in roots if min(components[p][1])<=M)
            c['hull_cutoff_checks']+=1
for t in range(1,151):
    den=2**t*5**t
    # independently compute finite geometric sum with rational arithmetic
    total=s.Rational(1,2*5**t)
    for w in range(t+1):
        h=max(1,t-(5**w).bit_length()+1)
        while 2**h*5**w<=2**t: h+=1
        while h>1 and 2**(h-1)*5**w>2**t: h-=1
        total+=s.Rational(4,2**h*5**w)
    assert total<s.Rational(4*t+5,2**t)
    c['smooth_tail_checks']+=1
print(json.dumps(dict(c),sort_keys=True))
