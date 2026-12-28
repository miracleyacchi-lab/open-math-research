from pathlib import Path
import sys,re,json,csv,ast,itertools,collections
w=Path(__file__).resolve().parents[2];d=Path(__file__).resolve().parent;p=w/'h3-recovery-1227/u5-port-join/source38/PaperPackage38/references';j=json.loads(Path('/tmp/h3-u5-1228/pool-index.json').read_bytes());q=Path('/tmp/h3-1228-shared-selected');src=(p/'JDirect.lean').read_text();verified={tuple(u)for u in ast.literal_eval(re.search(r'def Verified : List Quad := (\[[^\n]+?\])',src)[1])}
poss=[];pool={}
for n,z in j.items():
 m=re.search(r'(\d+)_(\d+)_(\d+)_(\d+)_(\d+)_(\d+)$',n)
 if not m: continue
 a,b,c,r,h,sz=map(int,m.groups());
 if not(0<h<=sz and sz<=r):continue
 pool[n]=[a,b,c,r,h,sz]
for row in csv.DictReader((p/'J81.tsv').open(),delimiter='\t'):
 a,b,c,r=at=[int(row[k])for k in ['a','b','c','r']];parts=[]
 for m,(A,B,C,R,h,n)in pool.items():
  for side,(a0,b0)in enumerate(((A,B),(B,A))):
   if a<a0 or b<b0 or n//h>min(a0,b0)or h>c:continue
   k=n//h;cost=R+(a-a0)*(b0-k)+(b-b0)*(a-k)
   if cost<=r:parts.append((h,n,m,side,cost))
 hist=[(10**10,None)for _ in range(c+1)];hist[0]=(0,None)
 for u in range(1,c+1):
  for h,n,m,side,cost in parts:
   if u>=h and hist[u-h][0]+n<hist[u][0]:hist[u]=(hist[u-h][0]+n,(h,n,m,side,cost))
 xs=[];u=c
 if hist[u][0]<=r:
  while u:
   h,n,m,s,cost=v=hist[u][1];xs.append(v);u-=h
 if xs:poss.append({'point':at,'verified28':tuple(at)in verified,'price':hist[c][0],'plan':xs})
(d/'possible-before-any-physical-type-or-kernel-acceptance.json').write_text(json.dumps(dict(pool_count=len(pool),raw_j81=81,candidates=poss,all_selected_modules=sorted({m for p in poss for _,_,m,_,_ in p['plan']})),indent=2)+'\n');print(len(pool),len(poss),'vs known',sum(x['verified28']for x in poss));print([(x['point'],x['price'])for x in poss if not x['verified28']][:40]);print('unique module candidates',len({m for p in poss for _,_,m,_,_ in p['plan']}))
