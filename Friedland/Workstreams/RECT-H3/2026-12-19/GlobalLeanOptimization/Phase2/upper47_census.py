"""Exact integer census, not a check of any Lean proof.
Uses only four real terminal predicates, not all propositions in V2.
'long' combines the divisible-axis gate and the reduced denominator <=4 gate.
"""
from math import gcd
from collections import Counter
from itertools import groupby

stats=Counter()
for a in range(25,48):
  for b in range(a,4*a):
    l=a+b-2; u=(a-1)*(b-1)
    for r,cs in groupby(range(max(b+1,2*l-5),u), key=lambda c:(a*b*c+l+c-1)//(l+c)):
      xs=list(cs)
      if a*b-r<=3*b: continue
      stats['formats']+=len(xs); stats['internal caps']+=1
      if r%a==0 or r%b==0:
        stats['axis raw and closed']+=len(xs);stats['axis full caps']+=1;continue
      cs2=[c for c in xs if c//gcd(c,r)<=4]
      stats['denom raw']+=len(cs2)
      m=max(cs2,default=xs[0]-1)
      stats['denom projected']+=m-xs[0]+1
      stats['denom full caps']+=int(m==xs[-1])
      stats['remaining (2 gates)']+=xs[-1]-m
      stats['remaining caps (2 gates)']+=int(m<xs[-1])
      e=a*b-r
      if m<xs[-1]:
        t=(e+l-1)//l
        m2=max([m]+[c for c in xs if 2*t<=a and c*t<=r])
        stats['matching projected added']+=m2-m
        stats['matching full caps added']+=int(m2==xs[-1])
        m=m2
      if m<xs[-1]:
        t=max(3,(2*e+l-1)//l)
        m2=max([m]+[c for c in xs if t<=a and ((c+1)//2)*t<=r])
        stats['pencil projected added']+=m2-m
        stats['pencil full caps added']+=int(m2==xs[-1])
        m=m2
      stats['remaining (4 gates)']+=xs[-1]-m
      stats['remaining caps (4 gates)']+=int(m<xs[-1])
print(*stats.items(),sep='\n')
