#!/usr/bin/env python3
"""Exact arithmetic regressions for grouped no-carry theorem (not a kernel proof)."""
from fractions import Fraction as F
from math import prod, gcd, lcm
from collections import Counter
import json


def factors(n):
    a=Counter();p=2
    while p*p<=n:
        while n%p==0:a[p]+=1;n//=p
        p+=1
    if n>1:a[n]+=1
    return a


def divs(n):return [d for d in range(1,n+1) if n%d==0]
def mu(n):
    f=factors(n)
    return 0 if any(x>1 for x in f.values()) else (-1)**len(f)
def phi(n):return sum(gcd(i,n)==1 for i in range(1,n+1))


def eval_packet(B,d):
    return prod((F(B**j+1)**mu(d//j) for j in divs(d)),start=F(1))


def rational_powers(p,b,n):
    powers=[1];y=[0];k=0;den=1
    for i in range(1,n+1):
        powers.append(powers[-1]*p)
        while den*b<=powers[-1]:den*=b;k+=1
        y.append(k)
    return powers,y


def max_partition(y):
    n=len(y)-1;R=[0]+[1]*n;witness=[()]+[(i,) for i in range(1,n+1)]
    checks=0
    for i in range(2,n+1):
        for j in range(1,i//2+1):
            checks+=1
            if y[j]+y[i-j]==y[i] and R[j]+R[i-j]>R[i]:
                R[i]=R[j]+R[i-j];witness[i]=witness[j]+witness[i-j]
        assert sum(witness[i])==i and len(witness[i])==R[i] and sum(y[j] for j in witness[i])==y[i]
    return R,witness,checks


def group_tests():
    count=Counter()
    for base in (2,4,8,5,25):
        for q in (3,5,7):
            for m in (1,2):
                g=q**m
                for d in range(1,18,2):
                    if gcd(d,q)>1:continue
                    left=prod(eval_packet(base,d*q**j) for j in range(m+1))
                    right=eval_packet(base**g,d)
                    assert left==right and right.denominator==1
                    x=base**g;D=x**phi(d);R=right/D
                    assert 1-F(1,x)<R<F(x,x-1)
                    # The signs of the ungrouped normalizations are opposite.
                    rad=prod(factors(d));s=mu(rad)
                    assert s==-mu(rad*q)
                    count['groups']+=1
    for B in (2,4,8,16,5,25):
        for d in range(1,201,2):
            x=B**(d//prod(factors(d)));R=eval_packet(B,d)/B**phi(d);sg=mu(prod(factors(d)))
            assert (R>1)==(sg==1)
            assert 1-F(1,x)<R<F(x,x-1)
            if sg==1:
                assert R<=1+F(1,x);count['positive_packets']+=1
            count['packet_envelopes']+=1
    return dict(count)


def normalization_tests(p,b,totals,targets,threshold):
    """Test all integer shifts near the admissible interval; outside trivially impossible.
    R in (1-1/x,x/(x-1)), F>=1 and F<T<2 imply U in (lower,upper).
    """
    cnt=Counter();powers,y=rational_powers(p,b,max(totals))
    for n,T,x in zip(totals,targets,threshold):
        assert 1<T<2
        lo=1-F(1,x);hi=T*F(x,x-1)
        assert hi<=2
        for w in range(n+1):
            for j in range(-y[w]-4,-y[w]+5):
                U=F(powers[w])*F(b)**j
                cnt['shifts']+=1
                if lo<U<hi:
                    assert 1<=U<2
                    assert (U==1)==(w==0)
                    if w:assert j==-y[w]
                    cnt['admitted_shifts']+=1
            # for w>0 closest lower candidate, all smaller shifts are smaller
            if w:assert F(powers[w],b**(y[w]+1))<=lo
            else:assert F(1,b)<=lo
        cnt['targets']+=1
    return dict(cnt)


def main():
    N=120;pow5,y=rational_powers(5,2,N);pow2,z=rational_powers(2,5,y[-1]+1)
    r2,w2,n2=max_partition(y);r5,w5,n5=max_partition(z)
    Xs=list(range(1,N+1));Ys=[y[x] for x in Xs];Zs=[Y+1 for Y in Ys]
    assert all(z[Z]==x for x,Z in zip(Xs,Zs))
    rec=[];best=F(2)
    for x in Xs:
        T=F(pow5[x],2**y[x]);assert (r2[x]==1)==(T<best)
        if T<best:rec.append(x);best=T
    result=dict(status='GROUP_NO_CARRY_EXACT_CONTROLS_ACCEPTED',group=group_tests(),
       binary=normalization_tests(5,2,Xs,[F(pow5[x],2**Y) for x,Y in zip(Xs,Ys)],[2**(Y+1) for Y in Ys]),
       five=normalization_tests(2,5,Zs,[F(2**Z,pow5[x]) for x,Z in zip(Xs,Zs)],[5**(x+1) for x in Xs]),
       DP_split_tests=n2+n5,record_checks=N,records=rec,table=[dict(X=x,Y=y[x],R2=r2[x],R5=r5[y[x]+1],binary_partition=w2[x],five_partition=w5[y[x]+1]) for x in Xs],
       examples=[dict(X=x,Y=y[x],binary_lcm=lcm(*range(1,y[x]+1)),five_lcm=lcm(*range(1,x+1))) for x in (17,18,20,31,34)])
    print(json.dumps(result,indent=2,sort_keys=True))

if __name__=='__main__':main()
