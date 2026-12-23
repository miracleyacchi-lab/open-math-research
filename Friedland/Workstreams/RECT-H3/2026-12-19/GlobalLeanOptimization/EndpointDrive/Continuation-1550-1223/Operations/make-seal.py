#!/usr/bin/env python3
"""Seal one independently accepted checkpoint (up to three receipts), without Lean rerun."""
import hashlib,io,json,re,sys,tarfile,os
from pathlib import Path
r=Path.cwd().resolve()
out=r/'h3-publish-1550-1223'
q=r/'h3-dispatch-2159'
k,*name=sys.argv[1:]
assert 1<=len(name)<=3 and len(set(name))==len(name)
ev={e['module']:e for line in (q/'events.jsonl').read_text().splitlines() if ((e:=json.loads(line))['status']=='accepted' or (e['status']=='already-accepted' and e['id'].endswith(('S3-CarryKOnly','S3-OriginalBothKOnly','S5-AtlasKOnly','RefinedKOnly','P50RecoveryKOnly')))) and 'fresh-selection' not in e['id']}
sha=lambda x:hashlib.sha256(x).hexdigest()
mapping=dict(source='lean',object='olean',strict='strict.log',kernel='kernel.log',accepted='accepted',audit='audit-decls',guard='guard.tsv')
files={}; mods=[]
for m in name:
 e=ev[m]
 t=json.loads((q/'inbox'/f'{e["id"]}.json').read_text())
 p=Path(t['stage']).resolve(); assert p.is_relative_to(r)
 row={}
 for k1,v in mapping.items():
  n=f'{m}.{v}'; row[k1]=n; files[n]=(p/n).read_bytes()
 for ext in ['olean.private','olean.server','ir','ir.sig','ilean','konly.guard.tsv','first-timeout.kernel.log','path-error.kernel.log','strict-reuse.sha256','kernel.timeout.log','guard.strict.tsv']:
  n=f'{m}.{ext}'
  if (p/n).is_file():files[n]=(p/n).read_bytes();row.setdefault('companions',[]).append(n)
 pin={n:h for h,n in (l.split() for l in files[row['accepted']].decode().splitlines())}
 assert all(sha(files[n])==h for n,h in pin.items())
 assert sha(files[row['source']])==t['source_sha256']
 if e['status']=='accepted':
  assert sha(files[row['source']])==e['source_sha256']
  assert sha(files[row['object']])==e['object_sha256']
 else:
  assert e['id'].endswith(('S3-CarryKOnly','S3-OriginalBothKOnly','S5-AtlasKOnly','RefinedKOnly','P50RecoveryKOnly'))
  if e['id'].endswith('P50RecoveryKOnly'):
   before=json.loads((p/(m+'.konly.ticket.json')).read_text())['before_sha256']
   assert all(sha((p/n).read_bytes())==h for n,h in before.items())
   assert 'exit=0' in files[row['kernel']].decode()
   for z in ('NATIVE-K-PROVIDERS.tsv','NATIVE-K-PATH.txt','konly-recovery1550.sh',m+'.konly.ticket.json'):
    files[m+'.'+z]=(p/z).read_bytes()
  elif e['id'].endswith('RefinedKOnly'):
   before={n:h for h,n in (line.split() for line in (p/(m+'.strict-reuse.sha256')).read_text().splitlines())}
   assert all(sha(files[n])==h for n,h in before.items())
   assert 'exit=0' in files[row['kernel']].decode()
   for z in ('NATIVE-K-PROVIDERS.tsv','NATIVE-K-PATH.txt','prepare-k1520.py','konly-direct1520.sh'):
    files[m+'.'+z]=(p/z).read_bytes()
  else:
   before={n:h for h,n in (line.split() for line in (p/'before.sha256').read_text().splitlines())}
   assert all(sha(files[n])==h for n,h in before.items())
   assert 'exit=0' in files[row['kernel']].decode()
   for special_name in ('before.sha256','K-ONLY-PROVIDER-SHA256.tsv','K-ONLY-PREPARATION.json','K-ONLY-RECEIPT-METADATA.json','LEAN_PATH.txt','replay-k-only.sh'):
    files[m+'.'+special_name]=(p/special_name).read_bytes()
   if (p/'DIFF.json').is_file():files[m+'.DIFF.json']=(p/'DIFF.json').read_bytes()
  row['verification_method']='Exact strict/source/object/audit SHA unchanged, independent K-only final receipt; prior initial K timeout recorded'

 roots=[p,*map(Path,t['lean_path'].split(':')),r/'h3-toolchain-0330/lean-4.33.1-linux/lib/lean']
 direct=['Init',*re.findall(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([A-Za-z0-9_.]+)\s*$',files[row['source']].decode(),re.M)]
 inputs=[]
 for x in dict.fromkeys(direct):
  path=x.replace('.','/')+'.olean'
  hit=next((j/path for j in roots if (j/path).is_file()),None)
  assert hit is not None,(m,x)
  item=dict(module=x,sha256=sha(hit.read_bytes()))
  for ext in ['.private','.server']:
   cp=Path(str(hit)+ext)
   if cp.is_file():item.setdefault('companions',{})[ext]=sha(cp.read_bytes())
  inputs.append(item)
 row['direct_inputs']=inputs
 if 'paper_row' in t:row['paper_row']=t['paper_row']
 if 'method' in t:row['verification_method']=t['method']
 if 'kernel_path' in t:row['actual_kernel_path']=t['kernel_path']
 providers=[]
 for src in re.findall(r'run_cmd x2Replay(?:[A-Za-z0-9_]+) "([^"]+)"',files[row['source']].decode()):
  path=Path(src);assert path.is_file() and path.is_relative_to(r)
  providers.append(dict(path=str(path.relative_to(r)),sha256=sha(path.read_bytes())))
 row['replay_inputs']=providers
 mods.append(row)
 category={'root':'Relink','early':'Relink','spine':'Recovery','minor':'Central','roster':'Central','local':'G9','alloc':'G9','centered':'Relink'}[e['lane']]
 d=out/'Verified'/category; d.mkdir(parents=True,exist_ok=True); (d/row['source']).write_bytes(files[row['source']])
files['BATCH.json']=json.dumps(dict(toolchain='Lean 4.33.1',mathlib='0df444a360eaa60ab8c11dca51a86af692955474',modules=mods,sha256={n:sha(b) for n,b in files.items()}),indent=2).encode()
d=out/'Seals'; d.mkdir(exist_ok=True)
a=d/(k+'.tar.gz')
with tarfile.open(a,'w:gz',compresslevel=5) as z:
 for n,b in sorted(files.items()):
  i=tarfile.TarInfo(n);i.size=len(b);i.mtime=0;z.addfile(i,io.BytesIO(b))
raw=a.read_bytes()
print(a.relative_to(out),len(raw),sha(raw),','.join(name),sep='\t')
