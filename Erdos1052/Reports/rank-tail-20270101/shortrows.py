import rank2 as base
from rank2 import *
base.T=[t for t in range(3,8193,2) if len(fac(t))==1]
base.sinks=[t for t in base.T if not supp(t)]
assert expgt(F(471,1000),ratio(base.sinks))
assert F(471,1000)+tail(1024,[3,5,7])+F(1,2**16)<F(693,1000)
for R in range(3,8193,2):
    assert expgt(F(646,1000),upper_one(R))
assert F(646,1000)+tail(8192,[3,5,7])+F(1,2**16)<F(693,1000)
from collections import Counter
import sys
B=2**18
J=tail(B,[3,5,7])+F(1,2**16)
cnt=Counter()
@lru_cache(None)
def supp(t):return frozenset(fac(t+1))-{2}
def good(x):
    return len(fac(x))==1
from collections import defaultdict
index=defaultdict(list)
for t in range(3,B+1,2):
    if good(t):index[supp(t)].append(t)
@lru_cache(None)
def many(S):
    ss=[frozenset()]
    for q in S:ss+=[v|{q} for v in ss]
    return sorted(t for v in ss for t in index.get(v,[]))
W=10**14
@lru_cache(None)
def data(S):
    v=many(S)
    weight=sum((W+t-1)//t for t in v)
    return v,weight
end=W*693//1000
@lru_cache(None)
def td(t):
    p,e=next(iter(fac(t).items()))
    return (p,e,{q:j for q,j in fac(t+1).items() if q>2})
@lru_cache(None)
def typ(q,p):
    if q%p==0:return -1
    s=0
    h=p-1
    while h%2==0:h//=2
    x=pow(q,h,p)
    while x!=1:
        s+=1
        x=x*x%p
    return s-1
@lru_cache(None)
def possible(S,q):
    if max(S)>80:return float('inf') # no pruning for this set
    return max([e for e in range(1,max(S)//2+1) if clean(q**e+1,S)]+[0])
def clean(z,S):
    for p in S|{2}:
        while z%p==0:z//=p
    return z==1
def ok(S,used,inc,chosen):
    forced=[p for p in S if inc[p]>possible(S,p)]
    if not forced:return True
    out=[p for p,e in used.items() if p not in S and e==1]
    A={typ(2,p) for p in out}
    if len(A)<=1 and -1 not in A:return True
    if len(forced)>1:return False
    q=forced[0]
    for s in A|{0}:
        if s<0:continue
        D={typ(q,p) for p in out if typ(2,p)!=s}
        if len(D)<=1 and -1 not in D:return True
    return False

def check(v,chosen):
    e={}
    inc=Counter()
    for t in chosen:
        p,b,f=td(t)
        e[p]=b
        inc.update(f)
    if any(inc[p]>e[p] for p in e):return False
    vals=[x for x in v if td(x)[0] not in e]
    def rec(i,P,Q,used,inc,chosen):
        cnt['nodes']+=1
        if P>=2*Q or not ok(S,used,inc,chosen):return
        poss=[]
        weight=0
        for j in range(i,len(vals)):
            t=vals[j]
            p,b,f=td(t)
            if p in used or inc[p]>b or any(q in used and used[q]<inc[q]+h for q,h in f.items()):continue
            poss.append(j)
            weight+=(W+t-1)//t
        if (2*Q-P)*W>2*Q*(weight+U):return
        if (2*Q-P)*W<=2*Q*U:
            cnt['near']+=1
            if cnt['near']<=10: print('near',chosen,flush=True)
            raise AssertionError("prefix unresolved")
            return
        for j in poss:
            if (2*Q-P)*W>2*Q*(weight+U):return
            t=vals[j]
            weight-=(W+t-1)//t
            p,b,f=td(t)
            ninc=inc.copy()
            ninc.update(f)
            rec(j+1,P*(t+1),Q*t,{**used,p:b},ninc,chosen+[t])
    rec(0,prod(x+1 for x in chosen),prod(chosen),e,inc,chosen)
def vector(t):return td(t)[2]
def plane(x,y):
    X=vector(x);Y=vector(y)
    for i in X:
        for j in Y:
            D=X[i]*Y[j]-X.get(j,0)*Y.get(i,0)
            if D:
                return (i,j,D,X,Y)
def inside(t,basis):
    i,j,D,X,Y=basis
    Z=vector(t)
    a=Z.get(i,0)*Y[j]-Z.get(j,0)*Y.get(i,0)
    b=X[i]*Z.get(j,0)-X.get(j,0)*Z.get(i,0)
    return all(D*Z.get(r,0)==a*X.get(r,0)+b*Y.get(r,0) for r in S)
U=int(J*W)+1
rows=[(t,td(t)[0],supp(t)) for t in range(3,8193,2) if good(t) and supp(t)]
for x,p,s in rows:
 if x>1024:break
 for y,q,u in rows:
    if y<=x or p==q or s==u and len(s)==1:continue
    S=s|u
    basis=plane(x,y)
    if not basis:continue
    v,weight=data(S)
    if weight+U<end:continue
    v=[t for t in v if (not supp(t) or t>=y or (t>=x and supp(t)<=s))]
    if sum((W+t-1)//t for t in v)+U<end:continue
    v=[t for t in v if inside(t,basis)]
    if sum((W+t-1)//t for t in v)+U<end:continue
    cnt['tested']+=1
    check([t for t in v if not supp(t) or t>=y or (t>=x and supp(t)<=s)],[x,y])
print(cnt,flush=True)
assert cnt['near']==0
print('prefix case passed')
