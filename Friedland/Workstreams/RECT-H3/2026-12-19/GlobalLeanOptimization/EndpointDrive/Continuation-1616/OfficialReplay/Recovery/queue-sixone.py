"""Ready-only gate for original same-name SIX_ONE sources; no compiler here."""
from pathlib import Path as P
import csv,hashlib,json,re,sys,time
w=P.cwd().resolve();d=w/'h3-sixone-1616/base';a=w/'h3-input-1616/extracted';q=w/'h3-dispatch-1616/inbox'
std=[P(x) for x in (w/'h3-toolchain-0330/LEAN_PATH').read_text().strip().split(':') if P(x).is_dir()]
std.append(w/'h3-toolchain-0330/lean-4.33.1-linux/lib/lean');std=list(dict.fromkeys(std))
core=[w/'h3-sixone-1616/core-r2',w/'h3-sixone-1616/core-relink']
rec=w/'h3-sixone-1616/received-selected';prior=w/'h3-sixone-restore-1521';spare=w/'h3-scope-1521/SpareAntecedent-selected-objects'
paths=[d,w/"h3-sixone-1616/repair-1616",*core,rec,prior,spare,*std];lp=':'.join(map(str,paths))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
hdr={}
named={x['filename']:x['module'] for x in csv.DictReader((a/'RECOVERED-OBJECTS.tsv').open(),delimiter='\t')}
for l in (w/'h3-input-1616/RECOVERED-HEADERS.tsv').read_text().splitlines():
 p,k,h=l.split('\t');m=named.get(P(p).name)
 if m:hdr[m]=tuple(dict.fromkeys(h.split(',')))
def accepted(p,m):
 r=p/(m+'.accepted')
 if not r.is_file():return False
 try:return all(sha(p/n)==h for h,n in [l.split() for l in r.read_text().splitlines()])
 except (OSError,ValueError):return False
def imports(s):return re.findall(r'^\s*import\s+([A-Za-z0-9_.]+)',s.read_text(),re.M)
# only receipt-checked original sources, never overwrite any staged file
for p in (a/'verified_records').glob('SixOne*/receipt.json'):
 r=json.loads(p.read_text());m=r['key']['module']
 if m in ('SixOneOddBudgetD1','SixOneD1OddRoster','SixOneActualCoreRoster'):continue
 s=p.parent/(m+'.lean')
 if not s.exists() or sha(s)!=r['key']['source']:continue
 if (d/(m+'.lean')).exists():continue
 if any((x/(m+'.olean')).is_file() for x in [rec,prior,*core]):continue
 (d/(m+'.lean')).write_bytes(s.read_bytes());(d/(m+'.audit-decls')).write_text('\n'.join(r['key']['decls'])+'\n');(d/(m+'.original-receipt.json')).write_bytes(p.read_bytes())
# actual old binary headers from attachment; new accepted source files in exact selected dirs.
def ready(m,seen=frozenset()):
 if m in seen:return False
 rel=P(*m.split('.')).with_suffix('.olean')
 p=next((x for x in paths if (x/rel).is_file()),None)
 if p is None:return False
 if p==spare or p in std:return True
 if p==rec:
  if m=='SixOneOddBudgetD1':return accepted(prior,m)
  if m not in hdr:return False
  return all(ready(x,seen|{m}) for x in hdr[m])
 if not accepted(p,m):return False
 src=p/(m+'.lean')
 return all(ready(x,seen|{m}) for x in imports(src))
existing={json.loads(p.read_text())['module'] for p in q.glob('*.json')}
for src in sorted(d.glob('SixOne*.lean')):
 m=src.stem
 if m.endswith('.original-audit') or m in existing or (d/(m+'.olean')).exists():continue
 if not (d/(m+'.audit-decls')).is_file():continue
 if not all(ready(x) for x in imports(src)):continue
 depth_file=d.parent/'CRITICAL-DEPTH.tsv'
 depth={row['module']:int(row['longest_import_distance_from_CriticalGrid']) for row in csv.DictReader(depth_file.open(),delimiter='\t')} if depth_file.exists() else {}
 j=dict(lane='early',module=m,stage=str(d),lean_path=lp,source_sha256=sha(src),deps=[],priority=max(-232,-191-2*depth.get(m,0)))
 p=q/f'early-{m}-actual-ready-1616.json';t=p.with_suffix('.tmp');t.write_text(json.dumps(j));t.replace(p)
 print('queued',m)
# exact source frontiers; not a mathematical missing count.
with (d.parent/'READY-STATE.tmp').open('w') as o:
 print('module\tstatus\tblocked_direct_imports',file=o)
 for src in sorted(d.glob('SixOne*.lean')):
  m=src.stem
  if m.endswith('.original-audit'):continue
  fail=[x for x in imports(src) if not ready(x)]
  state='accepted' if accepted(d,m) else 'blocked' if fail else 'ready'
  print(m,state,','.join(fail),sep='\t',file=o)

(d.parent/'READY-STATE.tmp').replace(d.parent/'READY-STATE.tsv')
