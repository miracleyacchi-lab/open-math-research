#!/usr/bin/env python3
"""Exact finite certificate: no shrink-compatible zero partition of return identity."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
import json
from pathlib import Path

# Terms U,-V,-x,+y,+Uy,-Vy,-xz,+yz; exponent columns x,y,z,w,m.
E=[(0,0,1,0,1),(0,0,0,1,1),(1,0,0,0,0),(0,1,0,0,0),(0,1,1,0,1),(0,1,0,1,1),(1,0,1,0,0),(0,1,1,0,0)]
SIG=(1,-1,-1,1,1,-1,-1,1)

# Any such block is strictly positive or negative when 0<w<z<y<x<1, m>=2,
# D=U-V=(x-y)(1+z)/(1+y)<x-y. The extra pair rule uses the same strict inequality.
BAD={ (0,1):'U>V', (2,3):'x>y', (4,5):'Uy>Vy', (6,7):'xz>yz',
      (0,5):'U>V>Vy', (0,6):'U=mz>xz', (0,1,2):'D<x-y<x',
      (0,1,3):'D+y>0', (2,7):'x>y>yz', (5,6,7):'-Vy-z(x-y)<0',
      (0,1,2,3):'D<x-y'}

def partitions(items):
    if not items:
        yield (); return
    a,*rest=items
    for k in range(1,len(rest)+1):
        for tail in combinations(rest,k):
            b=(a,)+tail
            if abs(sum(SIG[i] for i in b))==len(b): continue
            rem=tuple(i for i in rest if i not in tail)
            for p in partitions(rem): yield (b,)+p

def constraints(P):
    out=[]
    for b in P:
        for i in b[1:]:
            v=tuple(a-c for a,c in zip(E[i],E[b[0]]))
            out.extend([(v,0),(tuple(-x for x in v),0)])
    out.extend([(tuple(int(i==j) for j in range(5)),-1) for i in range(4)])
    return out

def fourier_motzkin(rows):
    """Return a nonnegative integer Farkas combination or None (feasible)."""
    n=len(rows)
    work=[(a,b,tuple(int(i==j) for j in range(n))) for i,(a,b) in enumerate(rows)]
    remaining=set(range(5))
    while True:
        for a,b,c in work:
            if not any(a) and b<0:return c
        if not remaining:return None
        j=min(remaining,key=lambda j:(sum(a[j]>0 for a,b,c in work)*sum(a[j]<0 for a,b,c in work),j))
        remaining.remove(j)
        pos=[r for r in work if r[0][j]>0]; neg=[r for r in work if r[0][j]<0]
        nxt=[r for r in work if not r[0][j]]
        for a,b,c in pos:
            for d,e,f in neg:
                u,v=-d[j],a[j]
                nxt.append((tuple(u*x+v*y for x,y in zip(a,d)),u*b+v*e,tuple(u*x+v*y for x,y in zip(c,f))))
        # Exact duplicates: keeping strongest RHS is sufficient.
        best={}
        for a,b,c in nxt:
            if a not in best or b<best[a][0]:best[a]=(b,c)
        work=[(a,b,c) for a,(b,c) in best.items()]

def impossible_block(P):
    for b in P:
        if b in BAD:return BAD[b]
    if (0,2) in P and (1,3) in P:return 'U=x,V=y contradict D<x-y'
    return None

def check_controls():
    # Generate actual rational solutions of the four-gap identity; not prime forests.
    count=0; distinct_patterns=set(); degenerate=0
    plist=list(partitions(tuple(range(8))))
    for den in (11,17,23,31):
        for a,b,c in combinations(range(1,den),3):
            z,y,x=F(a,den),F(b,den),F(c,den)
            for m in (2,4,8,10,20,50):
                w=z-(x-y)*(1+z)/(m*(1+y))
                if not 0<w<z:continue
                U,V=m*z,m*w
                v=(U,-V,-x,y,U*y,-V*y,-x*z,y*z)
                assert sum(v)==0 and U-V<x-y
                assert all(sum(v[i] for i in block)!=0 for block in BAD)
                assert not (v[0]+v[2]==v[1]+v[3]==0)
                count+=1
                if count%11==0:
                    for P in plist:
                        if len(P)>1 and all(sum(v[i] for i in B)==0 for B in P):
                            degenerate+=1;distinct_patterns.add(P)
    return {'rational_return_controls':count,'sampled_degenerate_partitions':degenerate,'distinct_sampled_degenerate_partitions':len(distinct_patterns)}

def main():
    cert=[]; feasible=0
    for P in partitions(tuple(range(8))):
        rows=constraints(P)
        c=fourier_motzkin(rows)
        if c is None:
            witness=next((d for d in product(range(-4,0),range(-4,0),range(-4,0),range(-4,0),range(-4,5)) if all(sum(a*x for a,x in zip(v,d))<=b for v,b in rows)),None)
            assert witness is not None
            reason=impossible_block(P);assert reason is not None
            cert.append({'partition':P,'kind':'impossible_zero','shrink_witness':witness,'reason':reason});feasible+=1
        else:
            assert all(x>=0 for x in c) and sum(c[i]*rows[i][1] for i in range(len(rows)))<0
            assert all(sum(c[i]*rows[i][0][j] for i in range(len(rows)))==0 for j in range(5))
            cert.append({'partition':P,'kind':'farkas','combination':c})
    assert len(cert)==339 and feasible==17
    Path('certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
    print(json.dumps({'status':'EXACT_SWITCH_PARTITIONS_CHECKED','partitions':len(cert),'farkas':len(cert)-feasible,'impossible_zero':feasible,**check_controls()},indent=2))
if __name__=='__main__':main()
