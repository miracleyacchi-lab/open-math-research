"""Incremental serialized import-header scan. No target module import."""
from pathlib import Path
import json,subprocess,os,sys
ROOT=Path(os.environ.get('H3_RESTORE_WORKSPACE',str(Path(__file__).resolve().parents[2]))).resolve()
C=ROOT/'h3-dot-integration-candidates'; BASE=ROOT/'h3-dot-base-recovery/base'
mf=C/'actual-project-import-closure.json'
old=json.load(mf.open()); graph=old['project']; roots=[Path(p) for p in old['roots']]
roots += [BASE/'now/selected-objects',BASE/'fc/selected-objects',BASE/'old/math']
stdlib=set(old['stdlib_direct']); unresolved=set()
priority=sys.argv[1:2]==['--focus']
if priority:
 frontier=sys.argv[2:];seen=set();queue=[]
 while frontier:
  n=frontier.pop()
  if n in seen or n in stdlib:continue
  seen.add(n)
  if n in graph:frontier.extend(graph[n]['imports'])
  else:queue.append(n)
else:queue=list(old['unknown_project'])+sys.argv[1:]
prefix=('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','Plausible','Cli','ProofWidgets','ImportGraph')
def find(name):
 rel=Path(*name.split('.')).with_suffix('.olean')
 return next((p/rel for p in roots if (p/rel).is_file()),None)
false=[n for n in stdlib if not any(n==p or n.startswith(p+'.') for p in prefix)]
for n in false:stdlib.remove(n);queue.append(n)
newcount=0
while queue:
 batch=[]
 while queue and len(batch)<6:
  n=queue.pop()
  if n in graph or n in unresolved or n in stdlib:continue
  if any(n==p or n.startswith(p+'.') for p in prefix):stdlib.add(n);continue
  p=find(n)
  if p is None:unresolved.add(n);continue
  batch.append((n,p));graph[n]={'path':str(p),'bytes':p.stat().st_size,'imports':None}
 if not batch:continue
 cmd=[str(BASE/'v/runtime/bin/lean'),'-j1','-M1024','--run',str((C/'ReadOLeanDeps.lean') if (C/'ReadOLeanDeps.lean').is_file() else (ROOT/'h3-dot-base-recovery/restore-custody/ReadOLeanDeps.lean'))]+[str(p) for _,p in batch]
 out=subprocess.run(cmd,check=True,capture_output=True,text=True,timeout=120).stdout.splitlines()
 result=dict(l.split('\t',1) for l in out if '\t' in l)
 for m,p in batch:
  im=[x for x in result[str(p)].split(',') if x];graph[m]['imports']=im;queue.extend(im);newcount+=1
stdlib_roots=[Path(x) for x in os.environ.get('LEAN_PATH','').split(':') if x]+[BASE/'v/runtime/lib/lean',BASE/'old/math']
missing_stdlib=[m for m in sorted(stdlib) if not any((p/Path(*m.split('.')).with_suffix('.olean')).is_file() for p in stdlib_roots)]
if priority:unresolved.update(set(old['unknown_project'])-set(graph)-stdlib)
old.update({'roots':list(dict.fromkeys(str(p) for p in roots)),'unknown_project':sorted(unresolved),'stdlib_direct':sorted(stdlib),'missing_stdlib_direct':missing_stdlib})
tmp=mf.with_suffix('.next.json');tmp.write_text(json.dumps(old,indent=2)+'\n');tmp.replace(mf)
print('New header scans',newcount,'Total known',len(graph),'Unknown',len(unresolved), 'Missing stdlib',missing_stdlib)
print('Unknown names:',sorted(unresolved))
