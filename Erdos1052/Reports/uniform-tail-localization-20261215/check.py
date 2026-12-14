from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod
B=10**6
core={3,7,11,13,19,37,79,109,157,313}
# independently compute the entire admissible subtree table using smallest factors
spf=list(range(B+2))
for p in range(2,isqrt(B+1)+1):
    if spf[p]==p:
        for x in range(p*p,B+2,p):
            if spf[x]==x: spf[x]=p
ok={}; leaves=[]
for p in range(625,B+1,2):
    if spf[p]!=p: continue
    x=p+1; children=[]
    while x>1:
        q=spf[x]; x//=q
        if q not in (2,5): children.append(q)
    desc={p}
    for q in children:
        if q not in ok or desc & ok[q]: break
        desc |= ok[q]
    else:
        ok[p]=desc
        if not children: leaves.append(p)
assert len(ok)==63 and len(leaves)==17
# Exact infinite tail over formal leaf pairs; parity necessary because 3 is owned.
s=F(55,36)
for h in range(1,21):
    for w in range(10):
        m=2**h*5**w
        if m<=B+1 and (h+w)%2: s-=F(2,m)
assert s==F(12124939,921600000000)
T=s*F(B+2,B)
A=(1+F(1,2**18))*(1+F(1,5**4))
assert A<1+F(1,623)
assert A/((1+F(1,2**54))*(1+F(1,5**41)))>F(626,625)
assert prod(1+F(1,p) for p in core)==2/A
first=leaves[:6]; survivors=[]
for k in range(7):
    for ss in combinations(first,k):
        selected=set(ss); excluded=set(first)-selected
        upper=sum(F(1,p) for p,d in ok.items() if not d & excluded)+F(2*(len(leaves)-len(excluded)),B)+T
        lower=prod(1+F(1,p) for p in selected)
        if upper>=F(1,626) and lower<=A: survivors.append(selected)
minimal=sorted([sorted(s) for s in survivors if not any(t<s for t in survivors)])
assert len(survivors)==19
assert minimal==[[1249,1999],[1249,4999,5119,8191],[1279]]
orders=[]
for p in (1249,1279,2557,5113):
    for b in (2,5):
        x=b%p; k=1
        while x!=1: x=x*b%p;k+=1
        orders.append(k)
assert orders==[156,624,639,639,2556,2556,426,1704]
assert (2**142+1)%569==0 and spf[569]==569
assert 2*1249-1==11*227 and 2*5113-1==25*409
assert 2*1279-1==2557 and 2*2557-1==5113
assert (2**26+1)%157==0
print('eligible',len(ok),'leaves',len(leaves),'tail',s)
print('patterns',len(survivors),'minimal',minimal,'orders',orders)
print('PASS')
