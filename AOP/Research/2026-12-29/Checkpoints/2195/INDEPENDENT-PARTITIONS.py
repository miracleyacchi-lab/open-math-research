# Independent exact supplied-partition and roster check; no route/forest search or ranks.
from pathlib import Path
import sys,json,math
D=Path(sys.argv[1]); R=lambda f:json.loads((D/f).read_text())
key=lambda x:(tuple(x[0]),x[1],x[2],x[3])
prior=set()
for f in ['PRIOR/SMALL-MODERATE-ACCEPTED-PACKETS.json','PRIOR/NEW-FOREST-KEYS.json','PRIOR/PARENTS.json']:
 prior|={key(x) for x in R(f)}
prior|={(tuple(x['dims']),x['H'],x['C'],x['t']) for x in R('PRIOR/LIFTED.json')}
new={key(x) for x in R('GEOMETRY-PACKETS.json')+R('SCALAR-USED.json')}
assert len(prior)==601 and len(new)==11 and not prior&new
roots=R('PRIOR/REMAINING-ENDPOINTS.json');done=R('COMPLETED-ENDPOINTS.json')
assert len(roots)==len(done)==14 and {key(x) for x in roots}=={key(x) for x in done}
used=set()
for ds,H,C,n,hi,total,parts in done:
 P=math.prod(ds);G=sum(d-1 for d in ds)
 assert n==P-H and abs(n*(G+C)-P*C)<G+C
 assert hi==(n*G>=H*C)
 assert sum(c*m for (c,t),m in parts)==C and sum(t*m for (c,t),m in parts)==total
 assert total<=n if hi else total>=n
 for (c,t),m in parts:
  q=(tuple(ds),H,c,t)
  assert m>=1 and 0<=t<=n and q in (prior|new)
  assert (t*G>=H*c if hi else t*G<=H*c)
  if q in new:used.add(q)
assert used==new
print('PASS fixed exact supplied partition certificates, 14 distinct former residuals, all 11 new keys consumed, no new search')
