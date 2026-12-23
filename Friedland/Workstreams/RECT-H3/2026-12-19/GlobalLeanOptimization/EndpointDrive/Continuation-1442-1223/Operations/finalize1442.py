from pathlib import Path as P
import csv,collections,hashlib,json,tarfile,shutil,sys
R=P.cwd();out=R/'h3-publish-1442-1223';O=out/'Operations';Q=R/'h3-dispatch-2159';D=R/'h3-root-1442'
assert (Q/'STOP').exists()
lines=(Q/'events.jsonl').read_text().splitlines()[int((D/'BASE-EVENT-COUNT').read_text()):]
ev=[json.loads(x) for x in lines]
assert not ({x['id'] for x in ev if x['status']=='dispatched'}-{x['id'] for x in ev if x['status']!='dispatched'})
t0=min(x['t'] for x in ev);ids={x['id'] for x in ev}
(O/'EVENTS-1442.jsonl').write_text('\n'.join(lines)+'\n')
tickets=[];files=set();deferred=[]
for f in sorted((Q/'inbox').iterdir()):
 if not f.is_file():continue
 try:j=json.loads(f.read_text())
 except Exception:continue
 if not isinstance(j,dict) or not {'stage','module'}<=j.keys():continue
 res=Q/'log'/f'{f.stem}.result.json'
 if f.stem not in ids and f.stat().st_mtime<t0:continue
 if f.stem not in ids and res.exists() and json.loads(res.read_text()).get('t',0)<t0:continue
 s=P(j['stage']);m=j['module'];rr=json.loads(res.read_text()) if res.exists() else {'status':'not-dispatched'}
 if f.suffix=='.json' and not res.exists():
  dest=f.with_suffix('.withdrawn')
  if dest.exists():dest=f.with_suffix('.withdrawn-1442')
  f.rename(dest);deferred.append(str(dest.relative_to(R)));f=dest
 tickets.append({'ticket':str(f.relative_to(R)),**rr,'module':m,'stage':str(s.relative_to(R))})
 files.add(f)
 for ext in ('result.json','log'):
  p=Q/'log'/f'{f.stem}.{ext}'
  if p.is_file():files.add(p)
 # save all failed or unstarted exact sources; accepted quartet is in seal
 if rr.get('status') not in ('accepted','already-accepted'):
  for ext in ('lean','audit-decls','strict.log','kernel.log','guard.tsv','olean','olean.private','olean.server','ir','ilean'):
   p=s/f'{m}.{ext}'
   if p.is_file() and p.stat().st_size<3_000_000:files.add(p)
(O/'DEFERRED-AT-FINAL.txt').write_text('\n'.join(deferred)+'\n')
(O/'TICKET-STATUS-1442.json').write_text(json.dumps(tickets,ensure_ascii=False,indent=2)+'\n')
# include actual lane sources, diagnostics, raw generation, scripts, small receipts.
for name in ['h3-root-1442','h3-early-1442-1223','h3-xinput-1442','h3-xalloc-1442','h3-small-1442','h3-four-1442']:
 d=R/name
 for f in d.rglob('*'):
  if f.name in ('V24-full.txt','V24-ref.tex','V24.txt'):continue
  if not f.is_file() or f.is_symlink() or any(x in f.parts for x in ('objects','FreshFinal','Receipts','__pycache__','FullStandardOverlay','StandardOverlay','DirectResearch','NativeKOnlyOverlay','flat-provider-all','relative-provider-all','all-provider-overlay')) or f.stat().st_size>3_000_000:continue
  if f.stat().st_mtime<t0:continue
  if f.suffix in ('.py','.sh','.npz','.txt','.md','.json','.tsv','.csv','.lean','.audit-decls','.accepted','.log') or 'PENDING' in f.name or 'SHA256' in f.name:
   files.add(f)
# Preserve the failed Common exact structural K-only attempt (not accepted),
# including the complete relative provider manifest rather than a symlink tree.
for f in (R/'h3-xinput-1442/S5-CommonKOnly').glob('*'):
 if f.is_file() and not f.is_symlink():files.add(f)
# Exclude manifests already archived in the published exact delta unless provenance is needed for new direct consumer.
with tarfile.open(O/'RESUME-1442.tar.gz','w:gz',compresslevel=6) as t:
 for f in sorted(files):
  if f.is_file() and f.is_relative_to(R):t.add(f,arcname=f.relative_to(R))
rows=list(csv.DictReader((out/'METRICS.tsv').open(),delimiter='\t'))
summary=['Distinct sealed paired module receipts '+str(len(rows))+' (includes diagnostic and exact replay, not proof percentage)']
for k in ('strict','audit','kernel'):
 a=[r for r in rows if r[k+'_s'] and r[k+'_peak_kib']]
 summary.append(f'{k}: sum {sum(float(r[k+"_s"]) for r in a):.3f}s; peak {max((int(r[k+"_peak_kib"]) for r in a),default=0)} KiB')
summary += ['dispatcher results '+str(dict(collections.Counter(x['status'] for x in ev if x['status']!='dispatched'))),
 'hold event sum %.3fs, external wait event sum %.3fs (not wall clock)'%(sum(x.get('hold_s',0) for x in ev),sum(x.get('external_wait_s',0) for x in ev)),
 'first to last dispatched/result wall %.3fs'%(max(x['t'] for x in ev)-min(x['t'] for x in ev)),
 'new optional pending tickets withdrawn '+str(len(deferred))]
(O/'MEASURED-SUMMARY.txt').write_text('\n'.join(summary)+'\n')
print('\n'.join(summary));print('resume files',len(files),'bytes',(O/'RESUME-1442.tar.gz').stat().st_size)
