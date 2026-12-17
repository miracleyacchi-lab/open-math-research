#!/usr/bin/env python3
"""Validate only integer domains and constant-rank compression, not tensor rank."""
from collections import Counter
def critical(a,b,c):
    L=a+b-2
    return (a*b*c+L+c-1)//(L+c)
def row(a,b,c):
    L=a+b-2
    E=a*b-critical(a,b,c)
    guards=[c<=L+4, a<=12, E<=3*b, 13<=a<=24 and b>=65,
     13<=a<=24 and b<=64 and c<=2*L-6,
     13<=a<=24 and b<=34 and c>=2*L-5,
     13<=a<=24 and 35<=b<=64 and c>=2*L-5,
     25<=a<=47 and b>=400*a,
     25<=a<=47 and 4*a<=b<400*a and c<=L+b,
     25<=a<=47 and 4*a<=b<400*a and c>L+b,
     25<=a<=47 and b<4*a and c<=2*L-6,
     25<=a<=47 and b<4*a and c>=2*L-5, a>=48]
    return next(i for i,x in enumerate(guards,1) if x)
def plateau(a,b,c):
    L=a+b-2; R=critical(a,b,c); E=a*b-R
    assert E>=L>0
    return (max(b+1,(R-1)*L//(E+1)+1),min((a-1)*(b-1)-1,R*L//E))
all_cases, endpoints, per_row, crossings=Counter(),Counter(),Counter(),Counter()
for a in range(13,25):
    for b in range(a,65):
      seen=set()
      for c in range(b+1,(a-1)*(b-1)):
        R=critical(a,b,c);i=row(a,b,c)
        lo,hi=plateau(a,b,c)
        assert lo<=c<=hi and critical(a,b,lo)==critical(a,b,hi)==R
        if lo>b+1: assert critical(a,b,lo-1)<R
        if hi<(a-1)*(b-1)-1: assert critical(a,b,hi+1)>R
        all_cases[i]+=1
        if c==hi: endpoints[i]+=1
        if (i,R) not in seen: seen.add((i,R));per_row[i]+=1
        if i!=row(a,b,hi):crossings[i,row(a,b,hi)]+=1
assert sum(all_cases.values())==365855
assert (per_row[3],per_row[5],per_row[6],per_row[7])==(37386,26430,15783,53416)
print('Narrow finite range: 13 <= a <= 24, a <= b <= 64')
print('row and all triples:', sorted(all_cases.items()))
print('row-clipped representatives:', sorted(per_row.items()))
print('global constant-R endpoints:', sorted(endpoints.items()))
print('triples moved to a different row by global projection:', sorted(crossings.items()))
print('TOTAL',sum(all_cases.values()),sum(per_row.values()),sum(endpoints.values()))
