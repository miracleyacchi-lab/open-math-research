#!/usr/bin/env python3
"""Arithmetic partition only for the frozen narrow 13–24 paper box."""
from collections import Counter
from math import gcd
import json
r=Counter()
by=Counter()
for a in range(13,25):
    for b in range(a,65):
        L=a+b-2
        for c in range(b+1,(a-1)*(b-1)):
            E=a*b*L//(L+c)
            R=a*b-E
            assert (R-1)*(L+c)<a*b*c<=R*(L+c)
            if c<=L:
                gate='short'
            elif c<=L+4:
                gate='gap1to4'
            elif E<=2*b:
                gate='narrow_smallDeficit_SECOND'
            elif E<=3*b:
                gate='narrow_smallDeficit_THIRD'
            elif c<=2*L-6:
                gate='LOWER'
            elif b<=34:
                gate='LOWER34'
            else:
                gate='UPPER35'
            r[gate]+=1
            if gate.startswith('narrow_smallDeficit'):
                assert c>=2*L-5
                by[a,gate]+=1
assert r['LOWER']==26430 and r['LOWER34']==25726 and r['UPPER35']==77642
assert r['short']==9064 and r['gap1to4']==2232
assert r['narrow_smallDeficit_SECOND']+r['narrow_smallDeficit_THIRD']==224761
assert sum(r.values())==365855
print(json.dumps({'scope':'finite strict paper partition, no grid checks',
                  'by_region':r,'total':sum(r.values()),
                  'small_deficit':{str(a):{k:by[a,k]for k in ('narrow_smallDeficit_SECOND','narrow_smallDeficit_THIRD')}for a in range(13,25)}} ,indent=2))
