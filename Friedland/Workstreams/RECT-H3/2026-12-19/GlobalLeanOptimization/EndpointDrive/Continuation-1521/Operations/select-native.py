#!/usr/bin/env python3
"""Static original names plus receipt-checked deliberate relinks. NEVER invokes Lean."""
from pathlib import Path
from collections import defaultdict, deque
from functools import cache
import argparse,csv,hashlib,os,re,shutil
R=Path.cwd().resolve(); D=R/'h3-scope-1521'
a=argparse.ArgumentParser(); a.add_argument('--old',action='store_true'); a.add_argument('--p37',action='store_true'); a.add_argument('--materialize',action='store_true'); args=a.parse_args()
mode=('P37' if args.p37 else 'P38')+('Old' if args.old else ''); base_mode=mode.removesuffix('Old'); base=R/'h3-publish-1237/OfficialReplay/FinalUnion'
def tsv(p):return list(csv.DictReader(p.open(),delimiter='\t'))
@cache
def sha(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
orig={x['module']:x for x in tsv(base/f'{base_mode}-SELECTED.tsv')}
front={x['module']:x for x in tsv(base/f'{base_mode}-FRONTIER.tsv')}
pins={}
for p in [R/'h3-p38-recovery-0412/legacy-basis/1920/Archives/Endpoints-1920.tar/Endpoints/Replay/KERNEL-SELECTED-OBJECTS.tsv',
          R/'h3-p38-recovery-0412/legacy-basis/1920/Archives/ResidualScope-1920.tar/ResidualScope/Replay/KERNEL-SELECTED-OBJECTS.tsv']:
 if not p.is_file():continue
 for l in p.read_text().splitlines():
  m,_,h=l.split('\t')
  if m not in pins: pins[m]=h
  elif pins[m]!=h: pins[m]=''
pins.update({m:x['olean_sha256'] for m,x in orig.items()})
std_dirs=[Path(x) for x in (R/'h3-toolchain-0330/LEAN_PATH').read_text().strip().split(':')]
std_dirs=[R/'h3-toolchain-0330/mathlib4/.lake/build/lib/lean',*std_dirs,R/'h3-toolchain-0330/lean-4.33.1-linux/lib/lean']
std_dirs=list(dict.fromkeys(p for p in std_dirs if p.is_dir()))
names=defaultdict(list); headers={}; bad={}; aggregate_headers={}
for pp in (D/'agg-387').glob('*/closure.tsv'):
 ticket=pp.with_name('ticket.json')
 if not ticket.is_file():continue
 from json import loads
 q=loads(ticket.read_text()); assert sha(pp)==q['closure_manifest_sha256']
 for ar in tsv(pp):
  if ar['header_source']=='standard boundary':continue
  assert ar['header_source'] in ('historical binary header','captured binary header')
  h=ar['object_sha256']; edges_ar=tuple(filter(None,ar['immediate_imports'].split(',')))
  old=aggregate_headers.get(h)
  assert old is None or set(old)==set(edges_ar),ar
  aggregate_headers[h]=edges_ar
meta=[D/'CAPTURED-NATIVE-HEADERS.tsv',D/'agg-387'/'CAPTURED-HEADERS.tsv',D/'agg-387'/'ROOT-CAPTURED-HEADERS.tsv',R/'h3-387-1521'/'metadata'/'headers.tsv']+list(R.glob('h3-publish-*/OfficialReplay/FinalUnion/*HEADERS*local'))+list((R/'h3-publish-0453/OfficialReplay').glob('*headers*.tsv'))+list(R.glob('h3-publish-*/OfficialReplay/Recovery/*HEADERS*local'))
for f in meta:
 if not f.is_file():continue
 for l in f.read_text().splitlines():
  r=l.split('\t',2)
  if len(r)==3 and r[1] in ('true','false'):
   p=(R/r[0]).resolve()
   if p.is_file():headers[p]=tuple(dict.fromkeys(x for x in r[2].split(',') if x))
for p in sorted(R.glob('h3-*')):
 if not p.is_dir() or p.name in ('h3-toolchain-0330','h3-scope-1521') or p.name.startswith('h3-dispatch'):continue
 for b in p.rglob('*.olean'):
  if b.is_file(): names[b.stem].append(b)
candidate_lists=[D/'RELINK-APPROVED.tsv']
allowed={}
for ap in candidate_lists:
 for row in tsv(ap):
  p=(R/row['path']).resolve(); m=row['module']; assert not m in allowed
  allowed[m]=p
def receipt(p):
 b=p.parent; m=p.stem
 f=b/(m+'.accepted')
 if not f.is_file():return False
 ls=[l.split() for l in f.read_text().splitlines()]
 suffixes=['lean','olean','strict.log','kernel.log']
 return len(ls)==4 and all(n==m+'.'+s and (b/n).is_file() and sha(b/n)==h for (h,n),s in zip(ls,suffixes))
forced={}
forced_provider={}
forced_record=[]
edge_headers={}
provider_conflicts={}
if not args.old:
 from json import loads
 requests=[('HIGHER',R/'h3-dispatch-1521/inbox/root-HigherWideSqrtScope1828-native-boundary-1521.json'),
           ('387',R/'h3-dispatch-1521/inbox/early-ThirdOfficialAfterRestored387Ends-native-1521.json')]
 for canonical in ('Case3aLocalAbstract0848','Case3aLowLive0848','Case3aRootReduction0848'):
  ts=[]
  for tp in (R/'h3-dispatch-1521/inbox').glob('*'+canonical+'*.json'):
   tj=loads(tp.read_text())
   if tj['module']!=canonical:continue
   op=Path(tj['stage'])/(canonical+'.olean')
   if receipt(op): ts.append((tp,sha(op)))
  hashes={h for _,h in ts}
  if len(hashes)>1:provider_conflicts[canonical]='multiple accepted incompatible canonical tickets, select by root review'
  elif ts:requests.append((canonical,min(ts)[0]))
 for label,ticket in requests:
  if not ticket.is_file():continue
  j=loads(ticket.read_text())
  root=j['module']; stage=Path(j['stage'])
  if not receipt(stage/(root+'.olean')):continue
  assert sha(stage/(root+'.lean'))==j['source_sha256']
  oldpath=list(dict.fromkeys([stage,*[Path(v) for v in j['lean_path'].split(':')]]))
  pending=[root]; walked=set()
  while pending:
   m=pending.pop()
   if m in walked:continue
   walked.add(m)
   rel=Path(*m.split('.')).with_suffix('.olean')
   p=next((v/rel for v in oldpath if (v/rel).is_file()),None)
   assert p is not None,(m,'missing in accepted provider ticket',label)
   if any(p.is_relative_to(v) for v in std_dirs):
    edge_headers[m]=(), 'standard boundary'; continue
   p=p.resolve();h=sha(p)
   if m in forced and h!=sha(forced[m]):
    provider_conflicts[m]=('forced path mismatch between '+forced_provider[m]+' '+sha(forced[m])+' and '+label+' '+h)
    continue
   forced[m]=p
   forced_provider.setdefault(m,label)
   if m in orig and orig[m]['kind']=='research' and pins[m]==h:
    ec=tuple(filter(None,orig[m]['immediate_imports'].split(','))); k='historical binary header'
   elif p in headers:ec=headers[p]; k='captured binary header'
   elif h in aggregate_headers:ec=aggregate_headers[h];k='captured binary header'
   elif any(sha(v)==h for v in names[p.stem] if v.resolve() in headers):
    use=next(v for v in names[p.stem] if v.resolve() in headers and sha(v)==h)
    ec=headers[use.resolve()]; k='captured binary header'
   elif p.with_suffix('.lean').is_file():
    ec=('Init',*re.findall(r'^import\s+([\w.]+)',p.with_suffix('.lean').read_text(),re.M)); k='accepted source approximation'
   else:
    ec=(); k='actual header needed'
   edge_headers[m]=(ec,k)
   forced_record.append((label,m,h,pins.get(m,''),p.relative_to(R),k,','.join(ec),str(receipt(p))))
   pending.extend(ec)
 for label,_ in requests:
  with (D/f'{mode}-{label}-EXACT-TICKET-CLOSURE.tsv').open('w') as f:
   print('provider\tmodule\tselected_sha256\told_p37_sha256\trelative_path\tedge_source\timmediate_imports\tlocal_four_part_receipt',file=f)
   for row in sorted(forced_record):
    if row[0]==label:print(*row,sep='\t',file=f) 
q=deque([('OfficialD2AfterG290203','target')])
if not args.p37:q.append(('GF5ShardF42772Grid','target'))
sel={};gaps=dict(provider_conflicts);edges={};adj=defaultdict(set);changes=set()
for m in allowed:
 assert allowed[m].name==m+'.olean' and receipt(allowed[m]), f'relink lacks checked 4-part receipt: {m}'
while q:
 m,parent=q.popleft(); adj[m].add(parent)
 if m in sel or m in gaps:continue
 rel=Path(*m.split('.')).with_suffix('.olean')
 st=next((p/rel for p in std_dirs if (p/rel).is_file()),None)
 if st:
  h=sha(st)
  if m in orig and orig[m]['kind']=='package-boundary' and h!=pins[m]:gaps[m]='standard SHA mismatch'
  else:sel[m]=(st,h,'standard',(),'standard boundary')
  continue
 h=pins.get(m,'')
 allp=names[rel.stem]
 from_exact=[p for p in allp if h and sha(p)==h]
 if m in forced:
  p=forced[m]; ident=forced_provider[m]+' accepted ticket' if sha(p)!=h else 'historical exact'
  if ident!='historical exact' and h:changes.add(m)
  if m in ('HigherWideSqrtScope1828','ThirdOfficialAfterRestored387Ends'):changes.add(m)
  if edge_headers[m][1]=='actual header needed':gaps[m]='read actual selected provider header';continue
 elif from_exact:
  p=next((v for v in from_exact if v.resolve() in headers),from_exact[0]); ident='historical exact'
 elif m in allowed:
  p=allowed[m]; ident='relink receipt'; changes.add(m)
 else:
  gaps[m]='missing original pin/hash or explicit relink; ' + str(len(allp))+' same-name object paths';continue
 objhash=sha(p)
 if m in orig and orig[m]['kind']=='research' and objhash==orig[m]['olean_sha256']:
  children=tuple(filter(None,orig[m]['immediate_imports'].split(','))); hsrc='historical binary header'
 elif m in edge_headers:children,hsrc=edge_headers[m]
 elif p.resolve() in headers:children=headers[p.resolve()]; hsrc='captured binary header'
 elif objhash in aggregate_headers:children=aggregate_headers[objhash]; hsrc='captured binary header'
 else:
  src=p.with_suffix('.lean')
  if not src.is_file():gaps[m]='selected bytes, but actual header/source unread';continue
  hsrc='accepted source approximation'; children=('Init',*re.findall(r'^import\s+([\w.]+)',src.read_text(),re.M))
 children=tuple(dict.fromkeys(children))
 sel[m]=(p,objhash,ident,children,hsrc)
 for ch in children:q.append((ch,m))
def affected(m): 
 seen=set(); que=deque([m])
 while que:
  u=que.popleft()
  for v in adj[u]:
   if v not in seen: seen.add(v);que.append(v)
 return seen-{'target'}
with (D/f'{mode}-NATIVE-SELECTED.tsv').open('w') as f:
 print('module\tstatus\tobject_sha256\texpected_old_sha256\tobject_path\timmediate_imports\theader_source',file=f)
 for m,(p,h,k,children,hsrc) in sorted(sel.items()): print(m,k,h,pins.get(m,''),p.relative_to(R),','.join(children),hsrc,sep='\t',file=f)
with (D/f'{mode}-NATIVE-FRONTIER.tsv').open('w') as f:
 print('module\tgate\told_sha256\timmediate_parents',file=f)
 for m,g in sorted(gaps.items()):print(m,g,pins.get(m,''),','.join(sorted(adj[m])),sep='\t',file=f)
with (D/f'{mode}-RELINK-REPLAY.tsv').open('w') as f:
 print('changed_module\tancestor_count\taffected_ancestors_not_historical_reuse',file=f)
 for m in sorted(changes):
  cone=affected(m);print(m,len(cone),','.join(sorted(cone)),sep='\t',file=f)
(D/f'{mode}-HEADER-TODO.paths').write_text(''.join(str(p)+'\n' for p,h,k,_,hs in sel.values() if hs=='accepted source approximation'))
print(f'{mode}: {sum(x[2]!="standard" for x in sel.values())} research; {sum(x[2]=="standard" for x in sel.values())} standard; {len(changes)} relinks; {len(gaps)} immediate gates; no Lean')
if args.materialize:
 assert not gaps,'refusing to materialize a frontier with unresolved dependencies'
 assert all(x[4]!='accepted source approximation' for x in sel.values()),'capture actual replacement module headers before root'
 out=D/(mode+'-selected-objects')
 assert not out.exists()
 out.mkdir()
 for m,(p,h,k,children,hsrc) in sel.items():
  if k=='standard':continue
  target=(out/Path(*m.split('.')).with_suffix('.olean'));target.parent.mkdir(parents=True,exist_ok=True)
  os.link(p,target);assert sha(target)==h,m
 (D/f'{mode}-LEAN-PATH').write_text(':'.join(str(x) for x in [out,*std_dirs])+'\n')
