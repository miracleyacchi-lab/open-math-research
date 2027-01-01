import hashlib, json, zipfile, collections, pathlib, sys, re
from pathlib import Path
H=lambda b:hashlib.sha256(b).hexdigest()
def digest(p):
 with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
e=zipfile.ZipFile('17065361208.zip')
v=zipfile.ZipFile('17099022466.zip')
assert digest(e.filename)=='e9b25f6f749a6e0ebbd96a94526f324637dec8d6ef3e9bbeb35b5d278b507e7f'
assert digest(v.filename)=='988fc29b93fddbaada6a9fba36d820e461933d0711c736d9cc9f32b811715601'
R=json.loads(e.read('endpoint/full_receipt.json'))
V=json.loads(v.read('review-repair/repair_receipt.json'))
R['case_modules']['8_33']='Bundle8_33'
assert set(R['case_modules'].values())==set(R['checked']['SquareAssembly']['dependencies'])
assert V['fresh_kernel_accepted'] and len(R['case_modules'])==61
D={**R['reused'],**R['checked']}
assert len(D)==15031 and all(R['closure'][k]==q['source'] for k,q in D.items())
assert json.loads(v.read('selected_olean_hashes.json'))=={k:q['olean'] for k,q in R['reused'].items()}
old=e.read('endpoint/failed/project/ReviewSquare.lean')
new=v.read('review-repair/ReviewSquare.lean')
assert old.replace(b'OMA.solution',b'ResearchVerification.Friedland.SquareH2.Review.solution')==new
D['ReviewSquare']=dict(source=V['new_review_sha256'],olean=V['new_review_olean_sha256'],dependencies={'SquareAssembly':D['SquareAssembly']['olean']},lean=V['compile'],audit=V['audit'],kernel=V['kernel'])
need={}
for k,q in D.items():
 assert all(D[n]['olean']==sha for n,sha in q['dependencies'].items()),k
 for ext,field in [('lean','source'),('olean','olean'),('log','lean'),('kernel','kernel'),('audit','audit')]:
  if field not in q:continue
  obj=q[field]
  if isinstance(obj,dict):
   assert obj['returncode']==0
   obj=obj['sha256']
  need[k+'.'+ext]=obj
def closure(root):
 seen=set(); stack=[root]
 while stack:
  k=stack.pop()
  if k in seen:continue
  seen.add(k);stack.extend(D[k]['dependencies'])
 return seen
used=closure('ReviewSquare')
print('modules',len(D),'reachable',len(used),'edges',sum(len(v['dependencies']) for v in D.values()),flush=True)
archives=json.loads(e.read('downloads.json'))
archives+=[dict(id=int(Path(z.filename).stem),sha256=digest(z.filename)) for z in (e,v)]
found={};sizes={};missing=[]
with zipfile.ZipFile('SquareH2-Recovered.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=3) as out:
 for info in archives:
  p=Path(str(info['id'])+'.zip')
  if not p.exists():missing.append(p.name);continue
  assert digest(p)==info['sha256'],p
  with zipfile.ZipFile(p) as z:
   for item in z.infolist():
    name=item.filename.split('/')[-1]
    if name not in need or name in found:continue
    b=z.read(item)
    if H(b)!=need[name]:continue
    found[name]=[p.name,item.filename];sizes[name]=len(b)
    if not name.endswith('.olean'):out.writestr('proof/'+name,b)
 print('missing archives',missing,'matches',len(found),'by extension',collections.Counter(Path(x).suffix for x in found),flush=True)
 print('unmatched',collections.Counter(Path(x).suffix for x in need.keys()-found.keys()), sorted(need.keys()-found.keys())[:8])
 Path('missing.txt').write_text('\n'.join(sorted(need.keys()-found.keys())))
 Path('index.json').write_text(json.dumps(found))
 cases={}
 for case,k in R['case_modules'].items():
  c=closure(k)
  cases[case]=dict(root=k,modules=len(c),source_bytes=sum(sizes.get(x+'.lean',0) for x in c),absent_sources=sum(x+'.lean' not in found for x in c),absent_objects=sum(x+'.olean' not in found for x in c),absent_logs=sum(x+'.'+t not in found for x in c for t in ['kernel','log']))
 report=dict(modules=len(D),reachable=len(used),edges=sum(len(v['dependencies']) for v in D.values()),missing_archives=missing,required=len(need),found=len(found),files=collections.Counter(Path(x).suffix for x in found),sizes={ext:sum(n for k,n in sizes.items() if k.endswith(ext)) for ext in ['.lean','.olean','.log','.kernel','.audit']},cases=cases)
 Path('report.json').write_text(json.dumps(report,indent=2))
 for name in ['report.json','index.json','missing.txt','recover.py']:
  out.write(name,name)
 for z in [e,v]:out.write(z.filename,z.filename)
 out.writestr('hashes.json',json.dumps(need))
 out.writestr('receipts.json',json.dumps(D))
 print('cases',len(cases),'sizes',report['sizes'],flush=True)
