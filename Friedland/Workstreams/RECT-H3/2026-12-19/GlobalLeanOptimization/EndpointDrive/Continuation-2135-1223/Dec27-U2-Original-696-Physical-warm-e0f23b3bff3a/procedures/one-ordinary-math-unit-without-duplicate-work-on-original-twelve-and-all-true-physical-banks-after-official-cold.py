from pathlib import Path as P
import subprocess as S,sys,os,json,hashlib,re
p=P(__file__).resolve().parent;r=p.parent; b=r/'restored-h3-1227';name=sys.argv[1]
assert re.fullmatch(r'[A-Za-z][A-Za-z0-9_]+',name)
if (p/'hold-new-U2-checks-until-U5-U4').is_file():print('unissued; previous priority hold not cleared',flush=True);sys.exit(75)
q=p/'actual-clipped-14319';sel=p/'selected'
src=next(f for f in (q/(name+'.lean'),sel/(name+'.lean')) if f.is_file())
orig=src.parent;ledger=p/('actual-clipped-14319-logs' if orig==q else 'checks-27');ledger.mkdir(exist_ok=True)
for phase in ('strict','audit','K'):
 prev=ledger/(name+'.'+phase+'.time')
 if prev.exists():
  if phase=='K' and prev.read_text().strip().endswith('exit=0'):print('pre-existing accepted; no rerun',name,flush=True);sys.exit(0)
  if not prev.read_text().strip().endswith('exit=0'):raise ValueError('requires distinct revised source, old '+str(prev))
if any((ledger/(name+'.'+k+'.time')).exists() for k in ('strict','audit')):raise ValueError('partially tested elsewhere: resume original run, not duplicate')
d=p/'future-ordinary-units'/name;d.mkdir(parents=True,exist_ok=True)
def put(path,val):
 if path.exists():assert path.read_bytes()==val,path
 else:path.write_bytes(val)
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
text=src.read_text(); ns=re.search(r'^namespace (\S+)',text,re.M)[1]
terms=[ns+'.'+s for s in re.findall(r'^theorem (\w+)',text,re.M)];assert terms
audit='import '+name+'\n'+''.join('#check @'+n+'\n#print axioms '+n+'\n' for n in terms)
put(d/src.name,src.read_bytes());put(d/(name+'.audit.lean'),audit.encode());put(orig/(name+'.audit.lean'),audit.encode())
paths=[orig,q,sel,p/'true-twelve-originals',p/'cold-joint',r/'u3-1227/cold-bank89',r/'u3-1227/cold-eleven89',r/'u4-1227/true1037-current-cold/objects']+[P(s) for s in (r/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':')]
dirs=list(dict.fromkeys(map(str,paths)))
pins={}
for mod in re.findall(r'^import ([\w.]+)',text,re.M):
 rel=mod.replace('.','/')+'.olean';file=next(P(q)/rel for q in dirs if (P(q)/rel).is_file());pins[mod]=sha(file)
spec={'module':name,'terms':terms,'physical_path':':'.join(dirs),'parent_objects':pins,'source_sha256':sha(src),'audit_sha256':sha(d/(name+'.audit.lean'))}
put(d/'source-inputs.json',(json.dumps(spec,sort_keys=True)+'\n').encode())
rc=S.run([sys.executable,str(p/'single-fifo-ticket-future-ordinary-official-root-checks.py'),str(d/'source-inputs.json')]).returncode
for stage in ('strict','audit','K'):
 for ext in ('time','log'):
  f=d/(stage+'.'+ext)
  if f.exists():put(ledger/(name+'.'+stage+'.'+ext),f.read_bytes())
if not rc:
 put(orig/(name+'.olean'),(d/(name+'.olean')).read_bytes())
 print('original-unit-ready',name,sha(orig/(name+'.olean')),flush=True)
sys.exit(rc)
