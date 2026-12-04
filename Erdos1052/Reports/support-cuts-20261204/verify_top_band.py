"""Exact incoming-cut identities, finite primary-row enumeration, and unsupplied targets."""
from collections import Counter
from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from math import prod
from verify_fully_closed_mesh import mesh, factor


def low_incidence(Y, L, rows):
    low, high = Counter(), Counter()
    large_outputs = []
    for p,t in rows.items():
        val = p**t
        dst = low if val <= L*Y else high
        if dst is high:
            large_outputs.append(val+1)
        for q,v in factor(val+1).items():
            if q>2 and Y < 2*q <= 2*Y:
                dst[q] += v
    assert 2*prod(large_outputs)>=1
    assert (Fraction(Y,2)**sum(high.values()))<=prod(large_outputs)
    return low, high


def count_all(Y,L):
    amount=0
    for p in range(2,L*Y+1):
        if factor(p)!={p:1}: continue
        u=p
        while u<=L*Y:
            amount+=sum(v for q,v in factor(u+1).items() if q>2 and Y<2*q<=2*Y)
            u*=p
    return amount


if __name__=='__main__':
    count=0
    for n,rows in [(6,{2:1,3:1}), (60,{2:2,3:1,5:1}), (90,{2:1,3:2,5:1}),
                   (87360,{2:6,3:1,5:1,7:1,13:1}),
                   (146361946186458562560000,{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1})]:
        assert prod(p**t for p,t in rows.items())==n
        for Y in (16,32,64,128,256,512):
            for L in (1,2,3):
                low,high=low_incidence(Y,L,rows)
                actual={p:t for p,t in rows.items() if p>2 and Y<2*p<=2*Y}
                assert low+high==actual
                assert sum(low.values())<=min(len(rows),count_all(Y,L))
                count+=1
        print(n,'exact cuts passed')
    print('total exact cuts',count)
    for a in (9,27,81,243,729):
        with redirect_stdout(StringIO()): B,rows=mesh(a)
        src={2:a,**rows}
        all_supply=Counter()
        for p,t in src.items():
            all_supply.update(factor(p**t+1))
        least=[p for p in rows if p<=B]
        upper=[p for p in least if B<2*p]
        P=max(rows)
        assert all_supply[P]>0 or a<100
        print('a B m-independent: cost-free missing/all |upper missing/all| max-is-binary-root',
              a,B,sum(all_supply[p]==0 for p in least),len(least),
              sum(all_supply[p]==0 for p in upper),len(upper),P in factor(2**a+1))
