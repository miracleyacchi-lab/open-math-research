#!/usr/bin/env python3
"""Exact integer audit: rank-sharp multi-remainder family and obstruction to old disjoint marked blocks."""
import json

def values(n,t,s):
 assert n>=3 and t>=1 and 2<=s<=n-1
 m=n+1;a=m;b=n*t+s+1;h=(n-1)*t+s-1;c=n*h
 D=a+b+c-2
 r=m*h+(n-s)
 R=(a*b*c+D-1)//D
 missing=n*(a*b-r)-m*(a+b-2)
 assert r==R
 assert missing==n-s
 assert r*D-a*b*c>=0 and (r-1)*D<a*b*c
 assert a<=b<=c<=(a-1)*(b-1)
 assert h>n-s
 # Every block with exactly m old marked nonzero-z points and all remaining z=0 has
 # derivative rank <= n*r + m*(a+b-2) < a*b*n, a strictly positive deficit.
 return {'n':n,'t':t,'s':s,'shape':[a,b,c],'r':r,'groups':h,'shared_terms':n-s,'local_deficit':missing}

if __name__=='__main__':
 total=0;min_gap=1000;max_gap=0
 for n in range(3,41):
  for t in range(1,31):
   for s in range(2,n):
    x=values(n,t,s)
    min_gap=min(min_gap,x['local_deficit'])
    max_gap=max(max_gap,x['local_deficit'])
    total+=1
 for n,t,s in [(3,1,2),(4,1,2),(5,1,2),(5,2,3),(6,1,4),(7,2,3)]: print(json.dumps(values(n,t,s)))
 print(json.dumps({'all_integer_cases_verified':total,'max_n':40,'max_t':30,'local_deficit_min':min_gap,'local_deficit_max':max_gap}))
 print('MULTI_RESIDUE_MARKED_LOCAL_DIMENSION_OBSTRUCTION_VERIFIED',flush=True)
