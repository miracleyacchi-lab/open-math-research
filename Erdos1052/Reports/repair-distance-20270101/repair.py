from math import prod,gcd
from itertools import combinations
from sympy import factorint
known=[6,60,90,87360,146361946186458562560000]
def sigma(f):
 return prod(p**e+1 for p,e in f.items())
def distance(f,g):
 return sum(f.get(p)!=g.get(p) for p in set(f)|set(g))
def repair(n,d):
 f=factorint(n)
 out=set()
 def dfs(A,B,left,z,used,x):
    w=gcd(A,B);A//=w;B//=w
    if A==B:
        assert sigma(factorint(x))==2*x
        out.add(x);return
    if A<B or not left or gcd(B,x)>1:return
    req=factorint(B)
    if len(req)>left:return
    lo=max(z,(A-1)//(A-B))
    hi=left*A//(A-B)
    if left==1:hi=min(hi,B//(A-B))
    for t in range(lo,hi+1):
        if (t+1)**left*B<t**left*A:break
        fac=factorint(t)
        if len(fac)!=1:continue
        p,e=next(iter(fac.items()))
        if len((used|{p})-set(f))+m>d:continue
        if p in used or e==f.get(p) or e<req.get(p,0):continue
        if len(req)==left and p not in req:continue
        dfs(A*t,B*(t+1),left-1,t+1,used|{p},x*t)
 for m in range(min(d,len(f))+1):
    for removed in combinations(f,m):
        fixed={p:e for p,e in f.items() if p not in removed}
        x=prod(p**e for p,e in fixed.items())
        dfs(2*x,sigma(fixed),d,2,set(fixed),x)
 return sorted(x for x in out if distance(f,factorint(x))<=d)
if __name__=='__main__':
 for n in known:assert sigma(factorint(n))==2*n
 for n in [650,406250,5746,16762]:
    for d in [2,3,4,5]:
        print(n,d,repair(n,d),flush=True)
