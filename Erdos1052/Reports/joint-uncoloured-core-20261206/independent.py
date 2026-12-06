# Independent integer-only regression of the lattice lemma, no Fraction.
from math import gcd
from itertools import product
import json
n=hit=boundary=0
for u,v,j,(qn,qd) in product(range(-9,10),range(-6,7),range(1,150),[(1,1),(9,10),(5,9),(99,100),(3,4)]):
    if gcd(j,10)>1: continue
    A=2**max(u,0)*5**max(v,0); B=2**max(-u,0)*5**max(-v,0)
    # f = j B qd / (A qn), and 1 <= f < 2
    fn=j*B*qd; fd=A*qn
    if not fd<=fn<2*fd: continue
    n+=1
    # Compare |j/T-1| against each of the two errors by cross multiplication.
    diff=abs(j*B-A)
    assert diff*qd <= A*(qd-qn) or diff*fd <= A*(fn-fd)
    small1=A*(qd-qn)<qd; small2=A*(fn-fd)<fd
    if small1 and small2:
        assert j==A==B==1 and u==v==0
        hit+=1
    if (A*(qd-qn)==qd or A*(fn-fd)==fd) and A*(qd-qn)<=qd and A*(fn-fd)<=fd:
        boundary+=1
print(json.dumps(dict(integer_models=n,strict_triggers=hit,boundary_cases=boundary),sort_keys=True))
