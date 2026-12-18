import json
from pathlib import Path
d=json.loads(Path('/tmp/h3-split-r2-nested-third170/Receipt.json').read_text())
for s in d['seats']:
 t=next(i for i,r in enumerate(s['tickets']) if r['combination'] is not None)
 n=s['tickets'][t]
 donor=n['owner']
 m,S,base,sb,w= (39,40,0,39,26) if donor==0 else (40,39,553,0,14)
 h=n['eval']-base-w
 V=list(range(h,h+n['combination']['dimension']))
 U=[j-base for j in [*n['pure'],n['eval']]]
 ext=list(r['mid'] for r in s['rows'] if r['kind']=='completion')
 res=[]
 for i,t in enumerate(s['tickets']):
  if t['combination'] is not None: continue
  rr=[t['eval'],*t['pure']]
  if t['owner']==(donor+1)%15:
   res.extend(n-sb for n in rr)
  else: ext.extend(rr)
 physical=[*range(base,base+m),*range(sb,sb+S),*range(79,118),*ext]
 assert len(set(physical))==len(physical) and max(physical)<593
 assert len(set(U))==len(U) and all(w<=n<m for n in U)
 assert len(set(V))==len(V) and all(0<=n<13 for n in V)
 assert len(set(res))==len(res) and all(0<=n<S for n in res)
 assert len(U)+len(V)+len(ext)+len(res)==27
 s['embedding']=dict(donor=donor,m=m,S=S,base=base,sb=sb,w=w,h=h,U=U,V=V,O=ext,I=res)
 print(s['seat'],s['embedding'])
Path('Embeddings.json').write_text(json.dumps([dict(seat=s['seat'],**s['embedding']) for s in d['seats']],indent=2)+'\n')
