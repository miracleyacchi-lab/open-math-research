from fractions import Fraction as F
from math import isqrt,prod
from functools import lru_cache
import json

def prime(n): return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
@lru_cache(None)
def path(p,j):
    if not j:return F(p+1,p-1)
    vals=[F(p+1,p),F(p+1,p)*F(14*p,14*p-2)]
    for m in (2,8):
        q=m*p-1
        if prime(q):vals.append(F(p+1,p)*path(q,j-1))
    return max(vals)
B=2**20
mixed=[];tail=F(0)
for w in range(1,10):
    h0=1
    for h in range(1,21):
        p=2**h*5**w-1
        if p>B:break
        if prime(p):mixed.append(p)
        h0=h+1
    tail+=F(4,2**h0*5**w)
tail+=F(5,2*5**10)
assert tail==F(566049,25600000000)
C0=prod(path(p,3) for p in (7,31,127))*F(3072,3071)
C3=F(112,75)
C=C0*C3/(1-tail-sum(F(2,p+1) for p in mixed if p>199))
assert C<F(2)/((1+F(1,1024))*(1+F(1,5**41)))
iso=F(4,3)*C0*prod(path(p,3) for p in mixed)/(1-tail)
assert iso*F(16,13)/path(7,3)<F(2)/((1+F(1,256))*(1+F(1,5**41)))
def calc(B,a,t):
    trees={};leafset=set()
    for p in range(3,B+1,2):
        if not prime(p):continue
        n=p+1;H=0
        while n%2==0:n//=2;H+=1
        children=[];valid=True
        for d in range(3,isqrt(n)+1,2):
            if n%d==0:
                n//=d
                if n%d==0:valid=False;break
                children.append(d)
        if not valid:continue
        if n>1:children.append(n)
        labels={p};leaves=set()
        for q in children:
            if q not in trees:valid=False;break
            s,l,h=trees[q]
            if s&labels:valid=False;break
            labels|=s;leaves|=l;H+=h
        if not valid:continue
        if not children:leaves={p};leafset.add(p)
        trees[p]=(labels,leaves,H)
    eta=F(2*len(leafset),B+1)+F(2,B)+2*t/(1-t)
    lo=2*(1-eta)*(1-t*t)/(1+F(1,2**a))
    by={l:[] for l in leafset}
    for p,(s,l,h) in trees.items():by[min(l)].append((p,s,l,h))
    hits=[];count=0
    def visit(avail,labels,num,den,roots):
        nonlocal count
        if not avail:
            count+=1
            if num<2*den and num*lo.denominator>=den*lo.numerator:hits.append((tuple(sorted(roots)),labels))
            return
        l=min(avail);visit(avail-{l},labels,num,den,roots)
        for p,s,ls,h in by[l]:
            if ls<=avail and not labels&s:visit(avail-ls,labels|s,num*(1<<h),den*p,roots+[p])
    visit(leafset,set(),1,1,[])
    common=sorted(set.intersection(*(s for r,s in hits)))
    assert {3,5,7}<=set(common)
    return dict(B=B,a=a,t=str(t),trees=len(trees),forests=count,hits=sorted(r for r,s in hits),common=common)
print(json.dumps(dict(C0=str(C0),C3=str(C3),mixed=sorted(mixed),T=str(tail),C_no_small_mixed=str(C),small=calc(1024,10,F(1,1024)),medium=calc(32768,15,F(1,32768)),large=calc(65536,24,F(1,2**24))),sort_keys=True,indent=2))
