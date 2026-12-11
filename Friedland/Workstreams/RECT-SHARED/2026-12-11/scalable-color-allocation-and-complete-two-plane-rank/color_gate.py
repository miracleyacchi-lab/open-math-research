"""Color theorem and the exact prior selected arithmetic comparison."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import importlib.util
def balanced(n,k):
    q,r=divmod(n,k);return [q+1]*r+[q]*(k-r)
def params(b,c,r=None):
    if r is None:r=(3*b*c+b+c)//(b+c+1)
    p,q,u,v=r-b,r-c,2*b-r,2*c-r;k,l=p-u,v-q
    if k<=0 or l<=0:return None
    d,h=divmod(u,k);e,j=divmod(q,l);H,J=k-h,l-j
    if d!=e or min(h,H,j,J)<=0:return None
    return d,h,H,j,J
@lru_cache(None)
def gate(d,h,H,j,J):
    hs,ts=balanced(h,H),balanced(j,J)
    aL,aR,bR=3*d+5,3*d+4,3*d+1
    return (all(sum(max(0,x-y) for y in ts)<=aL*x for x in set(hs))
            and all(sum(max(0,x-y) for x in hs)<=aR*y+bR for y in set(ts)))
def main():
    p=Path(__file__).resolve().parent.parent/'four-pole-private-pivot-and-mixed-grid'/'scan.py'
    spec=importlib.util.spec_from_file_location("old_scan",p)
    old=importlib.util.module_from_spec(spec);spec.loader.exec_module(old)
    C=Counter();miss=[]
    for b in range(5,301):
        for c in range(b+1,2*b-2):
            ok,r=old.profile(b,c);four,_=old.gate(b,c,r);ok=ok or four
            pars=params(b,c,r);new=pars is not None and gate(*pars)
            C['total']+=1;C['old']+=ok;C['gate']+=new;C['union']+=ok or new
            C['additional']+=new and not ok
            if not ok and not new:miss.append((b,c,r,pars))
    print(dict(C),'remaining',len(miss))
    for m in range(55,10001):
        assert gate(1,7*m+3,1,8*m-1,9)
    print('family arithmetic passed')
if __name__=='__main__':main()
