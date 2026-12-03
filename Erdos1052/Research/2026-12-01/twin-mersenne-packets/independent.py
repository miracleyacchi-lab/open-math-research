#!/usr/bin/env python3
"""Independently check complete prefix enumeration and exact certificates."""
import json,sys
from fractions import Fraction as F
from math import isqrt

def sieve(n):
    a=[True]*(n+1);a[0]=a[1]=False
    for i in range(2,isqrt(n)+1):
        if a[i]:
            for j in range(i*i,n+1,i):a[j]=False
    return a

def verify(r):
    a=sieve(8200);out=r['prefix'];H=out['cutoff'];assert H==1000
    actual={}
    # Independent increasing-vertex dynamic enumeration: child is still a root.
    for row in out['targets']:
        target=F(row['target']);states={(frozenset(),frozenset()):F(1)}
        for p in range(7,H+1,2):
            if not a[p] or p%3!=1 or (p+1)%5==0:continue
            n=p+1
            while n%2==0:n//=2
            C=[]
            for d in range(3,n+1,2):
                if d>n:break
                if a[d] and n%d==0:
                    C.append(d);n//=d
                    if n%d==0:break
            if n!=1:continue
            C=frozenset(C);add={}
            for (P,R),v in states.items():
                if C<=R and v*F(p+1,p)<target:
                    add[P|{p},(R-C)|{p}]=v*F(p+1,p)
                    if target==F(5,4):actual[str(p)]=sorted(C)
            states.update(add)
        assert len(states)==row['prefixes']
        best,roots=max((v*F(501,500)**len(R)*F(768,767),tuple(sorted(R))) for (P,R),v in states.items())
        assert best==F(row['max_upper']) and list(roots)==row['max_roots']
        assert best<target*F(959,960)==F(row['target_floor'])
    # All individually valid closures need not satisfy F<5/4. Check full set separately.
    states={(frozenset(),frozenset())}
    all_vertices={}
    for p in range(7,H+1,2):
        if not a[p] or p%3!=1 or (p+1)%5==0:continue
        n=p+1
        while n%2==0:n//=2
        C=[]
        for d in range(3,n+1,2):
            if d>n:break
            if a[d] and n%d==0:
                C.append(d);n//=d
                if n%d==0:break
        if n!=1:continue
        C=frozenset(C);add={(P|{p},(R-C)|{p}) for P,R in states if C<=R}
        if add:all_vertices[str(p)]=sorted(C)
        states|=add
    assert all_vertices==out['vertices']
    print('INDEPENDENT_PREFIX_ACCEPTED',len(all_vertices),*[v['prefixes'] for v in out['targets']])
    # Rational identities: check after denominator clearing at more points than polynomial degree.
    for name,entry in r['polynomials'].items():
        co=entry['coefficients'];shift=entry['shifted'];base=entry['base']
        assert len(co)==len(shift) and all(c>0 for c in shift)
        for x in range(base,base+len(co)+3):
            l=1+F(1,x)-F(1,x*x*(x-1));u=F(4*x,4*x-3)*(1+F(1,7*(4*x-4)))
            b1=F(7*x,7*x-4);b2=F(32*x,32*x-5);l2=F(4*x,4*x-1);t12=F(12*x,12*x-1);t48=F(48*x,48*x-1)
            if name=='u_ge_b1':v=u-b1;d=7*(x-1)*(4*x-3)*(7*x-4)
            elif name=='second_leaf':v=l-u*t12;d=7*x*x*(x-1)*(4*x-3)*(12*x-1)
            elif name=='first_parent':v=l-b1*l2*t48;d=x*x*(x-1)*(4*x-1)*(7*x-4)*(48*x-1)
            elif name=='second_parent':v=l-u*b2*t48;d=7*x*x*(x-1)*(4*x-3)*(32*x-5)*(48*x-1)
            elif name=='second_parent_not_root':v=l-u*F(16*x,16*x-3)*t48;d=7*x*x*(x-1)*(4*x-3)*(16*x-3)*(48*x-1)
            elif name=='second_parent_large_step':v=l-u*F(16*x,16*x-3)*F(32*(16*x-3),32*(16*x-3)-2)*t48;d=7*x*x*(x-1)*(4*x-3)*(48*x-1)*(256*x-49)
            else:raise AssertionError(name)
            assert v*d==sum(c*x**i for i,c in enumerate(co))==sum(c*(x-base)**i for i,c in enumerate(shift))>0
    print('INDEPENDENT_POLYNOMIAL_ACCEPTED',len(r['polynomials']))
    # LL using Mersenne bit-fold instead of division, and sieve for exponent primality.
    def llfold(p):
        assert a[p] and p>=3
        M=(1<<p)-1;s=4
        for _ in range(p-2):
            s=s*s-2
            if s<0:s+=M
            while s>M:s=(s&M)+(s>>p)
            if s==M:s=0
        return s
    rows=r['cores']['rows'];assert [v['c'] for v in rows]==list(range(3,r['cores']['limit']+1,2))
    counts={}
    for row in rows:
        c=row['c'];p=row['exponent'];assert p in (2*c+1,2*c+3)
        k=row['kind'];counts[k]=counts.get(k,0)+1
        if k=='exponent_composite':assert 1<row['divisor']<p and p%row['divisor']==0 and not a[p]
        elif k=='LL_nonzero':assert llfold(p)==int(row['residue'],16)!=0
        else:raise AssertionError(k)
    assert counts==r['cores']['counts']
    print('INDEPENDENT_CORE_CERTIFICATES_ACCEPTED',len(rows),counts)

if __name__=='__main__':verify(json.load(open(sys.argv[1])))
