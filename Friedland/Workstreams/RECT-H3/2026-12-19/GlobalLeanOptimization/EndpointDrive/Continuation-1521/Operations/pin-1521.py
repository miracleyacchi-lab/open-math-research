from pathlib import Path as P
from hashlib import sha256
import json
r=P.cwd(); out=r/'h3-publish-1521/OfficialReplay/Recovery'
pin=r/'h3-p38-recovery-0412/legacy-basis/1920/Archives/Endpoints-1920.tar/Endpoints/Replay/KERNEL-SELECTED-OBJECTS.tsv'
p={k[0]:k[-1] for l in pin.read_text().splitlines() if len(k:=l.split('\t'))==3}
q=r/'h3-dispatch-1521'
e=[json.loads(l) for l in (q/'events.jsonl').read_text().splitlines()]
for lane,name in [('spine','EXACT-SPINE-1521'),('early','EXACT-ALLOC-1521')]:
 with (out/(name+'.tsv')).open('w') as f:
  print('module\taccepted_source_sha256\taccepted_olean_sha256\texpected_old_olean_sha256\tidentity',file=f)
  for x in sorted(e,key=lambda v:v.get('module','')):
   if not (x['status']=='accepted' and x['lane']==lane):continue
   m=x['module'];t=json.loads((q/'inbox'/(x['id']+'.json')).read_text());d=P(t['stage'])
   h=sha256((d/(m+'.olean')).read_bytes()).hexdigest()
   b=sha256((d/(m+'.lean')).read_bytes()).hexdigest()
   assert x['object_sha256']==h and x['source_sha256']==b
   print(m,b,h,p.get(m,''),'exact' if p.get(m)==h else ('new-verified-variant' if m in p else 'no-historical-pin'),sep='\t',file=f)
