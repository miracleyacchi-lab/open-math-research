from collections import Counter
from pathlib import Path
from upper import label
res={i:Counter() for i in [34,35]}
seen=set()
for line in Path('keys.tsv').read_text().splitlines():
 a,b,c,r,C=map(int,line.split())
 assert 13<=a<=24 and a<=b<=64 and b<c<(a-1)*(b-1)
 L=a+b-2
 assert c>=2*L-5 and a*b-r>3*b
 assert c==C and c==r*L//(a*b-r)
 assert label(a,b,c)=='outside'
 assert (a,b,c) not in seen
 seen.add((a,b,c))
for a in range(13,25):
 for b in range(a,65):
  l=a+b-2
  for c in range(2*l-5,(a-1)*(b-1)):
   if a*b*l//(l+c)<=3*b:break
   t=label(a,b,c)
   if (a,b,c) in seen:
    assert t=='outside'
    t='new-rotor'
   res[34 if b<35 else 35][t]+=1
tot=Counter()
for sub,d in res.items():
 print(sub,dict(d),'total',sum(d.values()),'outside packet only',sum(d.values())-d['new-rotor'])
 tot+=d
print('combined',dict(tot),'total',sum(tot.values()),'outside packet only',sum(tot.values())-tot['new-rotor'])
assert len(seen)==tot['new-rotor']==206
