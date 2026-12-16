"""Convert one exactly verified multiplicity choice to coordinate lists."""
from pathlib import Path
import json,sys
p=Path(sys.argv[1]); out=Path(sys.argv[2]);out.mkdir(exist_ok=True)
for l in p.read_text().splitlines():
 s=json.loads(l);a,b,c,K,n=(s[k] for k in ('a','b','c','K','n'))
 X=[i*s['xstep']%K for i in range(a)]
 Y=[i*s['ystep']%K for i in range(b)]
 Z=[t for t,count in enumerate(s['z_multiplicities']) for _ in range(count)]
 used=[set(),set(),set()]
 def pick(i,A,w):
  j=next(j for j,x in enumerate(A) if x==w and j not in used[i])
  used[i].add(j);return j
 anchors=[[pick(i,A,w) for i,(A,w) in enumerate(zip((X,Y,Z),pts))] for pts in s['two_anchors']]
 data=[' '.join(map(str,(a,b,c,K,n,len(anchors))))]+[' '.join(map(str,x)) for x in (X,Y,Z)]+[' '.join(map(str,x)) for x in anchors]
 (out/f'{a}-{b}-{c}-K{K}-F{len(anchors)}.in').write_text('\n'.join(data)+'\n')
