#!/usr/bin/env python3
"""Independent bottom-up polynomial evaluation using nested tree tuples."""
import json, sys
from math import prod


def val(n):
    k=0
    while n % (5**(k+1)) == 0:
        k+=1
    return k


def model(fixture):
    parents,h,t=fixture
    def tree(i,cut):
        if i in cut:
            return -1
        return ((1<<h[i])*5**t[i])*prod(tree(j,cut) for j,p in enumerate(parents) if p==i)-1
    def roots(cut):
        return prod(tree(i,cut) for i,p in enumerate(parents) if p is None)
    F=2*roots(set())-1
    V=val(F)
    order=sorted(range(len(t)),key=lambda i:(t[i],i))
    checked=conditioned=0
    for k,i in enumerate(order):
        T=t[i]; low=order[:k]; cut=set(order[k:]); S=sum(t[j] for j in low)
        A=2*roots(cut)-1
        assert A%2 and (F-A)%5**T==0
        B=prod((1<<h[j])+1 for j in low)
        assert abs(A)<= (2*B+1)*5**S
        if T<=V:
            assert 5**T<=abs(A)
            assert 5**T<5**(S+sum(h)+1)
            conditioned+=1
        checked+=1
    if V>sum(t):
        J=sum(x>0 for x in t)
        assert J<len(t)
        C=2*prod((1<<x)+1 for x in h)+1
        c=0
        while 5**(c+1)<=C:c+=1
        assert sum(t)<=c*((1<<J)-1)
    return checked,conditioned,int(V>sum(t)),F


def main():
    d=json.load(open(sys.argv[1]))
    counts=[0,0,0]
    for f in d['fixtures']:
        *r,_=model(f)
        counts=[a+b for a,b in zip(counts,r)]
    assert counts==d['counts']
    for row in d['exact_source_forests']:
        *_, F=model(row['data'])
        assert F==5**row['e']
        _,h,t=row['data']
        assert row['H']==sum(h) and row['W']==sum(t)
        assert row['X']==row['e']-row['W']
    for row in d['bounds']:
        X,H,c=(row[k] for k in ('X','H5','c'))
        assert 2**H<5**X<2**(H+1)
        assert 5**c<=2*3**H+1<5**(c+1)
        assert row['e_upper_general']==X+c*(2**(H-1)-1)
    print('INDEPENDENT_FIVE_SOURCE_GAP_ARITHMETIC_ACCEPTED')
    print('6000 models;',counts[0],'cuts;',counts[1],'conditional gap checks;',counts[2],'models with v5(F)>W')
    print(len(d['exact_source_forests']),'exact unique-supply five-source forests;',len(d['bounds']),'bound rows')

if __name__=='__main__':main()
