from fractions import Fraction as F
from math import prod
from random import Random
Q=5**16
excluded=[(3,16,23),(5,16,7),(2,17,11),(7,16,71)]
for h,w,d in excluded:
    assert (pow(2,h,d)*pow(5,w,d)-1)%d==0 and 2**h*5**w-1>d
s=F(55,72*Q)-sum(F(1,2**h*5**w) for h,w,_ in excluded)+F(7,36*2**39)
# Independent finite partial sum + exact geometric remainders for the two parity rectangles.
assert sum(F(1,2**h*5**w) for h in range(1,81) for w in range(16,81) if (h+w)%2)<F(55,72*Q)
assert sum(F(1,2**h*5**w) for h in range(39,81) for w in range(1,81) if (h+w)%2)<F(7,36*2**39)
k=53; B=2**k; N=sum(k-2*w for w in range((k-1)//2+1))
assert N==729 and 5*2**39>=2*Q
removed=F(21,25)/(Q-F(1,3))+2*s/(1-F(1,Q))
tail=F(2*N+8*(k//2+1)+5,B)
error=F(2,2**40)+2*(F(1,5**41)+removed+tail)
assert error<F(1,2**35)
print('composite controls',len(excluded),'tail leaf count',N,'strict gap ratio',float(error*2**35))
# Exact pruning control with the known UPNs. Labels and exponents given independently.
known=[{2:1,3:1},{2:2,3:1,5:1},{2:1,3:2,5:1},{2:6,3:1,5:1,7:1,13:1},{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}]
checks=0
for fac in known:
    assert prod(p**e+1 for p,e in fac.items())==2*prod(p**e for p,e in fac.items())
    P=sorted(p for p,e in fac.items() if p!=2 and e==1)
    child={p:[r for r in P if (p+1)%r==0] for p in P}
    m={p:(p+1)//prod(child[p]) for p in P}
    for mask in range(1<<len(P)):
        bad=set()
        selected={m[p] for i,p in enumerate(P) if mask>>i&1 and m[p]>=4}
        if not selected: continue
        for p in P:
            if m[p] in selected or any(r in bad for r in child[p]): bad.add(p)
        q=F(min(selected),2)
        # Use exact retained reciprocal sum rather than the looser 21/25.
        bound=sum(F(1,r) for r in P if r not in bad)/(q-F(1,3))+sum(F(2,x-2) for x in selected)
        assert sum(F(1,p) for p in bad)<=bound
        checks+=1
print('actual pruning controls',checks)
