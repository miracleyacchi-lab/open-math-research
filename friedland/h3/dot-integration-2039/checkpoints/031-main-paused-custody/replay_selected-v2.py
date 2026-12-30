"""Rehydrate one or more sealed selected-closure manifests without repeating discovery.
Prerequisite: exact archived parent ZIPs / runtime / standard Mathlib restored by their own manifests.
This verifies object identity only, not theorem elaboration or kernel validation.
"""
from pathlib import Path
import hashlib,json,os,sys,subprocess
R=Path(os.environ.get('H3_RESTORE_WORKSPACE',str(Path(__file__).resolve().parents[2]))).resolve();D=R/'h3-dot-base-recovery/restore-custody';B=R/'h3-dot-base-recovery/base'
def sha(p):
 h=hashlib.sha256()
 with p.open('rb') as f:
  for q in iter(lambda:f.read(1024*1024),b''):h.update(q)
 return h.hexdigest()
if len(sys.argv)<2:raise SystemExit('usage: replay_selected.py SEALED_SELECTION.json [MORE...]')
seen={};parents=[];missing=[]
for f in sys.argv[1:]:
 m=json.load(Path(f).open())
 if m.get('unknown_project') or m.get('missing_stdlib_direct'):raise ValueError(('selection is incomplete',f))
 for a in m['project']:
  p=R/a['path'];rel=p.relative_to(R)
  if '..' in rel.parts or p.is_absolute() and not p.is_relative_to(R):raise ValueError(('unsafe path',p))
  if p in seen and seen[p]!=a['sha256']:raise ValueError(('selected path conflicting hashes',str(rel)))
  seen[p]=a['sha256']
  if p.is_file():
   assert p.stat().st_size==a['bytes'] and sha(p)==a['sha256'],('existing object SHA mismatch',str(rel))
  elif p.is_relative_to(B):missing.append((a,p))
  else:parents.append((a['module'],str(rel)))
if parents:raise SystemExit('Restore exact nested parent objects first: '+json.dumps(parents))
if missing:
 names=sorted({a['module'] for a,p in missing});estimate=sum(a['bytes'] for a,p in missing)
 env={**os.environ,'H3_RESTORE_WORKSPACE':str(R),'H3_PREDICT_BYTES':str(estimate)}
 print('Restore exact selected base objects',len(names),'bytes upper estimate',estimate,flush=True)
 proc=subprocess.run([sys.executable,str(D/'materialize-locked-v3.py'),*names],env=env,check=True,capture_output=True,text=True)
 print(proc.stdout,end='')
 if 'UNRESOLVED 0 []' not in proc.stdout:raise SystemExit('Incomplete exact base restoration')
for p,h in seen.items():
 assert p.is_file() and sha(p)==h,('restore SHA mismatch',str(p.relative_to(R)))
print('Selected exact bytes verified:',len(seen),'paths; not a Lean theorem check.')
