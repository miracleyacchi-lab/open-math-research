#!/usr/bin/env python3
"""Stage two original aggregate contours. No Lean invocation. Captured header rows required."""
import argparse, csv, hashlib, json, os, re
from pathlib import Path
from collections import defaultdict,deque
from functools import cache
R=Path.cwd().resolve(); D=R/'h3-scope-1521'; A=D/'agg-387'
a=argparse.ArgumentParser(); a.add_argument('--materialize',action='store_true'); a.add_argument('--final',action='store_true'); args=a.parse_args()
A.mkdir(exist_ok=True)
@cache
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def tsv(p):return list(csv.DictReader(p.open(),delimiter='\t'))
pin_archive=R/'h3-p38-recovery-0412/legacy-basis/1920/Archives/Endpoints-1920.tar/Endpoints/Replay/KERNEL-SELECTED-OBJECTS.tsv'
pins={m:h for m,_,h in (s.split('\t') for s in pin_archive.read_text().splitlines())}
agg={
'ThirdFiniteAllocationGridLatestRestoredNext':('h3-0857-early/legacy223-original/obj/ThirdFiniteAllocationGridLatestRestoredNext.olean','bd65447c667c54bba1ceaab494434614091b9595ba11905ac5456782164d9479'),
'ThirdFiniteAllocationGridResidualNext':('h3-1012-early/original-verified/ThirdFiniteAllocationGridResidualNext.olean','6233b81d58db7bbb3da119b4913fa3707f34cc0b2ef4abe32152d7fc27859fa8')}
overlap=R/'h3-recover-1300/overlap-exact/ThirdFiniteOverlapRecovered.olean'
assert overlap.is_file() and sha(overlap).startswith('7c5913b8')
pins['ThirdFiniteOverlapRecovered']=sha(overlap)
if args.final:
 agg['ThirdHistoricalNegative387RestoredClosed']=('h3-0857-early/legacy223-original/obj/ThirdHistoricalNegative387RestoredClosed.olean','ffb9bee7b65b867ca7225f86e99aca039f09b8448d320f5dac855aa567207812')
 agg['Plateau']=('h3-publish-0412/OfficialScope/Plateau.olean','c7fc6689e772842e4ae82a28c444d6e9169eb1481b9f6adf6c19b13353e293e6')
for m,(p,h) in agg.items():assert sha(R/p)==h; pins[m]=h
j=json.loads((R/'h3-dispatch-1207/inbox/early-ThirdAllocationPacketDispatchNext.json').read_text())
base=list(dict.fromkeys([R/'h3-early-1207-isolated',*map(Path,j['lean_path'].split(':'))]))
standard=[p for p in base if p.is_relative_to(R/'h3-toolchain-0330') and p.is_dir()]
old_sel={s['module']:s for s in tsv(R/'h3-publish-1237/OfficialReplay/FinalUnion/P37-SELECTED.tsv')}
old_obj=defaultdict(list)
for s in tsv(D/'P37-NATIVE-SELECTED.tsv'):
 p=R/s['object_path']
 old_obj[s['module']].append(p)
 if (h:=s['expected_old_sha256']) and s['status']=='historical exact' and s['module'] not in pins:pins[s['module']]=h
known={}
src_bysha={}
for m,_,path,h,imports,_ in (l.split('\t') for l in (R/'h3-relink-1237/closure-387.tsv').read_text().splitlines()):
 if path and h:
  p=R/path
  if p.is_file() and sha(p)==h:
   old_obj[m].append(p);src_bysha[h]=tuple(filter(None,imports.split(',')))
metas=[A/'CAPTURED-HEADERS.tsv',A/'ROOT-CAPTURED-HEADERS.tsv',R/'h3-387-1521/metadata/headers.tsv',*R.glob('h3-publish-*/OfficialReplay/FinalUnion/*HEADERS*local'),*R.glob('h3-publish-0453/OfficialReplay/*headers*.tsv'),R/'h3-0857-early/ORIGINAL-HEADERS.tsv']
for f in metas:
 if not f.is_file():continue
 for s in f.read_text().splitlines():
  fields=s.split('\t',2)
  if len(fields)==3 and fields[1] in ('true','false'):
   p=(R/fields[0]).resolve()
   if p.is_file(): known[p]=tuple(dict.fromkeys(filter(None,fields[2].split(','))))
sel_1207={s['module']:s for s in tsv(R/'h3-publish-1207/Recovery/Early/BRIDGE-TRANSITIVE-BOUNDARY.tsv')}
for m,s in sel_1207.items():
 p=R/s['actual_selection']
 if s['import_readback']=='previous header' and p.is_file() and sha(p)==s['actual_sha256']:
  known[p.resolve()]=tuple(filter(None,s['old_header_zone_or_source_imports'].split(',')))
actual_by_sha={sha(p):c for p,c in known.items()}
all_alloc=defaultdict(list)
for path in sorted(R.glob('h3-*')):
 if not path.is_dir() or path.name in ('h3-toolchain-0330','h3-scope-1521') or path.name.startswith('h3-dispatch'):continue
 for p in path.rglob('ThirdAlloc*.olean'):
  if p.is_file():all_alloc[p.stem].append(p)
header_todo=set()
for root,(anchor,anchor_hash) in agg.items():
 out=A/root; out.mkdir(exist_ok=True)
 rows={}; blocked={}; q=deque([(root,'target')])
 while q:
  m,par=q.popleft()
  if m in rows or m in blocked:continue
  rel=Path(*m.split('.')).with_suffix('.olean')
  if (obj:=next((p/rel for p in standard if (p/rel).is_file()),None)) is not None:
   rows[m]=(obj,sha(obj),'standard boundary',(),par);continue
  h=None
  if m==root:obj=R/anchor
  elif m in agg:obj=R/agg[m][0]
  elif m=='ThirdHistoricalNegative387Next' and args.final:
   obj=R/'h3-387-1521/native'/f'{m}.olean'
   receipt=obj.with_suffix('.accepted')
   if not obj.is_file() or not receipt.is_file():blocked[m]=('classifier Strict/independent acceptance not present',par);continue
   files=[obj.with_suffix('.lean'),obj,obj.with_suffix('.strict.log'),obj.with_suffix('.kernel.log')]
   raw=[l.split() for l in receipt.read_text().splitlines()]
   assert len(raw)==4 and all(n==f.name and sha(f)==h for (h,n),f in zip(raw,files))
  elif m=='ThirdFiniteOverlapRecovered':obj=overlap;h=pins[m]
  elif m.startswith('ThirdAlloc') and m not in ('ThirdAllocationPacketDispatchNext','ThirdAllocationArithmeticBridgeNext'):
   h=pins.get(m)
   if not h:blocked[m]=('allocation hash pin missing',par);continue
   cand=[p for p in all_alloc[m] if sha(p)==h]
   if not cand:blocked[m]=('allocation pinned bytes missing '+h,par);continue
   obj=next((p for p in cand if p.resolve() in known),cand[0])
  else:
   obj=next((p/rel for p in base if (p/rel).is_file()),None)
   if obj is None:blocked[m]=('accepted 1207 path missing',par);continue
  obj=obj.resolve(); oh=sha(obj)
  if h and h!=oh:blocked[m]=('wrong pinned digest',par);continue
  if obj in known:children=known[obj];conf='captured binary header'
  elif oh in actual_by_sha:children=actual_by_sha[oh];conf='captured binary header'
  elif m in old_sel and oh==old_sel[m]['olean_sha256']:
   children=tuple(filter(None,old_sel[m]['immediate_imports'].split(',')));conf='historical binary header'
  elif oh in src_bysha and src_bysha[oh]:
   # Some rows of closure-387.tsv are generated from source imports; inspect rather than treating as binary evidence.
   children=('Init',*src_bysha[oh]);conf='accepted source approximation';header_todo.add(obj)
  elif obj.with_suffix('.lean').is_file():
   children=('Init',*re.findall(r'^import\s+([\w.]+)',obj.with_suffix('.lean').read_text(),re.M));conf='accepted source approximation';header_todo.add(obj)
  else:
   blocked[m]=('capture actual header '+str(obj.relative_to(R)),par);header_todo.add(obj);continue
  children=tuple(dict.fromkeys(children));rows[m]=(obj,oh,conf,children,par)
  for ch in children:q.append((ch,m))
 manifest=out/'closure.tsv'
 draft=out/'closure.next.tsv'
 with draft.open('w') as f:
  print('module\tobject_sha256\tobject_path\theader_source\timmediate_imports\tfirst_parent',file=f)
  for m,(p,h,c,ch,par) in sorted(rows.items()):print(m,h,p.relative_to(R),c,','.join(ch),par,sep='\t',file=f)
 if (out/'ticket.json').exists():
  prior=json.loads((out/'ticket.json').read_text())
  assert sha(manifest)==prior['closure_manifest_sha256'] and draft.read_bytes()==manifest.read_bytes(), (root,'immutable prior materialized manifest differs')
  draft.unlink()
 else:draft.replace(manifest)
 with (out/'frontier.tsv').open('w') as f:
  print('module\tgate\tparent',file=f)
  for m,(g,par) in sorted(blocked.items()):print(m,g,par,sep='\t',file=f)
  for m,(p,h,conf,_,par) in sorted(rows.items()):
   if conf=='accepted source approximation':print(m,'capture actual header '+str(p.relative_to(R)),par,sep='\t',file=f)
 print(root,sum(x[2]!='standard boundary' for x in rows.values()),len(blocked),sum(x[2]=='accepted source approximation' for x in rows.values()))
 if not args.materialize or blocked or any(x[2]=='accepted source approximation' for x in rows.values()):continue
 mat=out/'selected'; mat.mkdir(exist_ok=True)
 for m,(p,h,c,children,par) in rows.items():
  if c=='standard boundary':continue
  rel=Path(*m.split('.')).with_suffix('.olean'); dest=mat/rel;dest.parent.mkdir(parents=True,exist_ok=True)
  if not dest.exists():os.link(p,dest)
  assert sha(dest)==h
  for ext in ('.server','.private'):
   q=Path(str(p)+ext)
   if q.is_file(): raise SystemExit('sidecar requires deliberate manifest pin: '+str(q))
 ticket={'mode':'native-K-only','module':root,'listed_changed_cone':[root],
         'closure_manifest':str(manifest),'closure_manifest_sha256':sha(manifest),
         'lean_path':':'.join(map(str,[mat,*standard])),'object_sha256':anchor_hash}
 q=out/'ticket.json'
 if q.exists():assert json.loads(q.read_text())==ticket
 else:q.write_text(json.dumps(ticket)+'\n')
(A/'HEADER-TODO.paths').write_text(''.join(f'{p}\n' for p in sorted(header_todo)))
