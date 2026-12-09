#!/usr/bin/env python3
"""Exact integer checks for the all-length interval Fibonacci induction.
Finite regressions are not the general proof. All generated abstract rows
are synthetic unless expressly labelled as an admitted local source.
"""
from collections import Counter
from itertools import product
from random import Random
import json


def fibonacci(n):
    F = [0, 1]
    while len(F) <= n:
        F.append(F[-1] + F[-2])
    return F


def state(rows):
    # Each witness (k,t,A) encodes an interval [k,i) with t=min h,
    # A=sum m, and d_k<t. A dead interval can never become active again.
    active=[]
    for k,(h,m,d) in enumerate(rows):
        active=[(a,min(t,h),A+m) for a,t,A in active if min(t,h)>rows[a][2]]
        if h>d:
            active.append((k,h,m))
    return active


def direct_state(rows):
    out=[]
    t=None
    A=0
    for k in range(len(rows)-1,-1,-1):
        h,m,d=rows[k]
        t=h if t is None else min(h,t)
        A+=m
        if t>d:
            out.append((k,t,A))
    return list(reversed(out))


def advance(active, rows, h, m, d):
    out=[(a,min(t,h),A+m) for a,t,A in active if min(t,h)>rows[a][2]]
    if h>d:
        out.append((len(rows),h,m))
    return out


def debt(active):
    return max([0]+[t-A for _,t,A in active])


def verify(rows,V,F,counts,full=False):
    v=V
    vs=[V]
    ss=[0]
    active=[]
    for i,(h,m,d) in enumerate(rows):
        s=debt(active)
        assert h>=0 and m>=0 and d>=0
        assert d>=s and h+m+d<=v
        assert v<=F[i+2]*V and 2*v-s<=F[i+3]*V
        if full:
            assert active==direct_state(rows[:i])
            counts['direct_interval_states']+=1
        nex=advance(active,rows[:i],h,m,d)
        sp=debt(nex)
        vp=v+h
        assert vp<=2*v-s<=F[i+3]*V
        if h>d:
            assert sp>=h-m
            assert 2*vp-sp<=3*v-s
            counts['case_new_witness']+=1
        elif 2*h<=F[i+1]*V:
            assert 2*vp-sp<=2*F[i+2]*V+F[i+1]*V
            counts['case_small_inactive']+=1
        elif s==0:
            assert 2*vp-sp<=3*v-s
            counts['case_no_debt']+=1
        else:
            k,t,A=next((k,t,A) for k,t,A in active if t-A==s)
            assert 2*rows[k][2]<vs[k]<=F[i+1]*V<2*h
            if t<=h:
                assert sp>=s-m
                assert 2*vp-sp<=3*v-s
                counts['case_retained_witness']+=1
            else:
                assert k==i-1
                assert A==rows[i-1][1]
                assert v+A<=2*vs[i-1]-ss[i-1]<=F[i+2]*V
                assert sp>=h-A-m
                assert 2*vp-sp<=(2*v-s)+(v+A)
                counts['case_shortened_witness']+=1
        assert 2*vp-sp<=F[i+4]*V
        counts['verified_abstract_rows']+=1
        active=nex
        v=vp
        vs.append(v); ss.append(sp)
    if full:
        assert active==direct_state(rows)
    assert v<=F[len(rows)+2]*V
    return v


def enumerate_rows(V,n,F,counts):
    def rec(rows,active,v):
        if len(rows)==n:
            verify(rows,V,F,counts,True)
            counts['exhaustive_profiles']+=1
            return
        s=debt(active)
        for d in range(s,v+1):
            for h in range(v-d+1):
                for m in range(v-d-h+1):
                    rec(rows+[(h,m,d)],advance(active,rows,h,m,d),v+h)
    rec([],[],V)


def main():
    F=fibonacci(260)
    counts=Counter()
    for V,n in ((1,5),(2,3),(3,3)):
        enumerate_rows(V,n,F,counts)
    rng=Random(1052)
    for _ in range(1000):
        V=rng.randint(1,200)
        n=rng.randint(1,70)
        v=V
        rows=[]; active=[]
        for i in range(n):
            s=debt(active)
            # Vary between maximal h and random use of the row budget.
            d=s+rng.randrange(v-s+1) if rng.randrange(3)==0 else s
            h=rng.randrange(v-d+1) if rng.randrange(3)==0 else v-d
            m=rng.randrange(v-d-h+1)
            active=advance(active,rows,h,m,d)
            rows.append((h,m,d));v+=h
        verify(rows,V,F,counts,True)
        counts['random_profiles']+=1
    # Explicit test of the only delicate branch, with nonzero old multiplier.
    fixture=[(9,1,0),(8,0,8),(11,0,7)]
    # For the second row, t=9>h=8 and old debt 8; third debt is 7.
    assert verify(fixture,10,F,counts,True)==38
    counts['targeted_shortening_profiles']+=1
    # Equality examples of every length, not actual prime forests.
    for n in range(1,201):
        rows=[(F[i+1],0,F[i]) for i in range(n)]
        assert verify(rows,1,F,counts,True)==F[n+2]
        counts['sharpness_profiles']+=1
    print(json.dumps({'counts':dict(sorted(counts.items())),
                      'all_cases_exercised':all(counts[k]>0 for k in (
                          'case_new_witness','case_small_inactive','case_no_debt',
                          'case_retained_witness','case_shortened_witness')),
                      'pass':True},indent=2))

if __name__=='__main__':
    main()
