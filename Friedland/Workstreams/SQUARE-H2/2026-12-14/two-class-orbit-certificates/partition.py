"""Recompute the unrestricted two-class arithmetic plans. No rank assertion."""
from pathlib import Path
from functools import lru_cache
import json
def plan(a,m,h):
    r=(a*m*m+a+2*m-3)//(a+2*m-2)
    q=(m-h)//2;k=r-a*q;d=a*(a-2*h-2)+4*k
    x=h*h-k-2*(h-1);y=h*h-k
    assert 0<=k<a and min(x,y,d)>0 and q*d>=k*x+(a-k)*y
    sizes=[x]*k+[y]*(a-k)
    N=sum(sizes)
    def contiguous(w):
        D=[q+1]*(a+1);D[0]=0
        for j in range(1,a+1):
            for i in range(j):
                n=sum(sizes[i:j])
                if n<=w:D[j]=min(D[j],D[i]+(n+d-1)//d)
        return D[a]
    def binary(test):
        lo=max(sizes);hi=N
        while lo<hi:
            w=(lo+hi)//2
            if test(w)<=q:hi=w
            else:lo=w+1
        return lo
    @lru_cache(None)
    def solve(i,j,w):
        if i+j==0:return 0,()
        best=(q+1,())
        for p in range(i+1):
            for s in range(j+1):
                n=p*x+s*y
                if not n or n>w:continue
                c,rest=solve(i-p,j-s,w);c+=(n+d-1)//d
                if c<best[0]:best=(c,rest+((p,s),))
        return best
    old=binary(contiguous)
    w=binary(lambda w:solve(k,a-k,w)[0])
    used,parts=solve(k,a-k,w)
    assert w<=old and used<=q and solve(k,a-k,w-1)[0]>q
    assert sum(p for p,s in parts)==k and sum(s for p,s in parts)==a-k
    def heads(t):return (t[0]*x+t[1]*y+d-1)//d
    types=sorted(set(parts))
    maximal=[t for t in types if not any(t!=u and t[0]<=u[0] and t[1]<=u[1] and heads(t)==heads(u) for u in types)]
    assert all(any(t[0]<=u[0] and t[1]<=u[1] and heads(t)==heads(u) for u in maximal) for t in types)
    return dict(a=a,m=m,old=old,w=w,groups=len(parts),types=len(maximal),heads=used,representatives=sum(map(heads,maximal)))
if __name__=='__main__':
    f=Path(__file__).resolve().parents[2]/'2026-12-13'/'diagonal-stack'/'inputs.json'
    P=[plan(a,m,h) for a,m,h,_ in json.loads(f.read_text())]
    assert len(P)==107
    print(json.dumps(P,indent=2))
    print('TOTAL',len(P),sum(p['w']<p['old'] for p in P),sum(p['groups']>1 for p in P),sum(p['heads'] for p in P),sum(p['representatives'] for p in P))
