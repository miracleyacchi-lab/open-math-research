#!/usr/bin/env python3
"""Compare symbolic upper bounds on the generic Gale defect; no conjecture extrapolation."""
from bisect import bisect_right
from collections import Counter

def bound(a,b,c):
    s=a+b-2; r=(a*b*c+s+c-1)//(s+c); d=a*b-r; q=d-s; h=r-c; sigma=h*d-r*q
    if q<2 or h<1: return None
    assert sigma>=0
    T=(a-2)*(b-2)+2; d1=s+1; k=3 if r<=T else d1
    assert k<=r
    D=lambda j:max(0,max(0,a-j)*max(0,b-j)-(r-j))
    # all these E(j) lower bounds follow from F042,F044 only
    base={1:q,2:2*q-D(2),k:d}
    more=base.copy()
    # additional conditional improvement from F034 local marked theorem
    for j in range(3,min(a,r)+1):more[j]=max(more.get(j,0),min(d,j*q))
    u=[max([2]+[d-D(j)-j*(s-mu) for j in range(1,a+1)]) for mu in range(1,s)]
    def ceiling(E):
        val=0
        for ell in range(1,q):
            w=max([2]+[v-j*(q-ell) for j,v in E.items()]);idx=bisect_right(u,d-w)
            if idx:val=max(val,min(c*ell,h*idx-sigma))
        return val
    old=max([0]+[min(r*ell,h*k*(q-ell)-sigma) for ell in range(1,q)])
    new=ceiling(base);new2=ceiling(more)
    assert new2<=new<=old
    return r,old,new,new2

if __name__=='__main__':
    C=Counter();best=[];zeros=[];total_old=total_new=total_more=0
    for a in range(4,13):
        for b in range(a,21):
            for c in range(b,min((a-1)*(b-1),60)+1):
                z=bound(a,b,c)
                if z is None:continue
                r,o,n,m=z;C['formats']+=1;C['strict_improvement']+=n<o;C['F034_further']+=m<n
                C['old_zero']+=o==0;C['new_zero']+=n==0;C['F034_zero']+=m==0
                if n==0<o:zeros.append((a,b,c,r,o,n,m))
                total_old+=o;total_new+=n;total_more+=m
                best.append((o-n,a,b,c,r,o,n,m))
    print(dict(C));print('SUM_BOUNDS',total_old,total_new,total_more)
    print('BEST_IMPROVEMENTS',sorted(best,reverse=True)[:12]);print('NEW_ZERO_CERTIFICATES',zeros[:30])
    checks=0;min_gap=None
    for a in range(4,51):
        for b in range(a,101):
            s=a+b-2
            for c in range(b,min((a-1)*(b-1),150)+1):
                r=(a*b*c+s+c-1)//(s+c);gap=(a-1)*(b-1)*c-r*(s-1)
                assert gap>0;min_gap=gap if min_gap is None else min(min_gap,gap);checks+=1
    print('SYNC_ARITHMETIC',checks,'MIN_GAP',min_gap)
