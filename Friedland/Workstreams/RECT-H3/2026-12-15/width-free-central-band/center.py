#!/usr/bin/env python3
"""Finite arithmetic only. Tests the two-size graph gates and all selected block budgets."""
import json
profiles=0
pairs=0
for a in range(40,185):
    for eta in range(a-4):
        A=a-1+eta
        g=a-5-eta
        q=eta+1
        if A<64 or 8*g<A:continue
        for b in (a,a+2,max(a,129+eta),a*a+9):
            if eta and b-1-eta<128: continue
            L=a+b-2
            E=2*L-A
            r=a*b-E
            d=E-L
            assert d==b-1-eta
            assert b+b-2+(g+q)*(b-1)+q==r
            p=(A+7)//8
            for c in {(r-1)*L//(E+1)+1,r*L//E}:
                assert (a*b*c+L+c-1)//(L+c)==r and b<c<(a-1)*(b-1)
                T=2*c-r
                assert T>=p*p and T%p<=T//p
                k,m=divmod(T,p)
                parts=[(p,k-m),(p+1,m)]
                free=c-sum((L*e//A)*count for e,count in parts)
                assert free>=0
                lower=upper=labels=rows=0
                for e,count in parts:
                    v,s=divmod(L*e,A)
                    bump=min(count,free) if s else 0
                    free-=bump
                    lower+=(count-bump)*s
                    upper+=bump*(A-s)
                    labels+=count*(2*v-e)+2*bump
                    rows+=count*(v-e)+bump
                assert lower==0 or free==0
                assert upper+free*A-lower==r*L-c*E and labels+2*free==r and rows+free==r-c
                profiles+=1
            for e in (p,p+1):
                for E2 in (p,p+1):
                    v=L*e//A
                    V=(L*E2+A-1)//A
                    n=2*v-e
                    N=2*V-E2
                    h=V-E2
                    assert n+N+1<=b and d-1>=g
                    assert v>e
                    assert g*h>A
                    assert b*e-n+e-(q*n+g*(v-e))==L*e-A*v
                    assert b*E2-N+E2-(q*N+g*h)==L*E2-A*V
                    assert min((g-i)*(h-i)+i*v for i in range(min(h,g)+1))>=2*A
                    pairs+=1
print(json.dumps(dict(status="PASS",profiles=profiles,ordered_block_gates=pairs)))
