# Compact published replay: exact protected-prefix identities, not H2 witnesses.
from itertools import product
from math import prod

def ev(p,b): return sum(c*b**i for i,c in enumerate(p))
def mul(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
count=0
for b,c,w,e in product((3,5,7,11),(2,4,8),range(3),range(1,41)):
    P=[0]*(w+1); P[w]=c; P[0]-=1
    C,rem=divmod(b**e+1,ev(P,b))
    if rem or C<2: continue
    D=[0]*max(len(P),e+1)
    for i,x in enumerate(P): D[i]+=C*x
    D[0]-=1; D[e]-=1
    assert ev(D,b)==0
    S=[i for i,x in enumerate(D[:e+1]) if x]
    assert S[0]==0 and S[-1]==e
    B=C*sum(map(abs,P))+1
    for u,v in zip(S,S[1:]):
        z=ev(D[:v],b)
        assert z and z%b**v==0 and abs(z)<=B*b**u
    count+=1
print('protected_prefix_identities=',count,'PASS',sep='')
