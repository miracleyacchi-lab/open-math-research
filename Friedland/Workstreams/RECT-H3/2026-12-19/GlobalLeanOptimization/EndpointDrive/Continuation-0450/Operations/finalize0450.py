from pathlib import Path
import subprocess,sys,hashlib,tarfile,json,csv,collections,shutil
R=Path.cwd();P=R/'h3-publish-0450';O=P/'Operations';Q=R/'h3-dispatch-2159';D=R/'h3-root-0450'
assert (Q/'STOP').exists()
n=int((D/'BASE-EVENT-COUNT').read_text());lines=(Q/'events.jsonl').read_text().splitlines();ev=[json.loads(x) for x in lines[n:]]
assert not {x['id'] for x in ev if x['status']=='dispatched'}-{x['id'] for x in ev if x['status']!='dispatched'}
with (O/'batch-final.paths').open('w') as f:subprocess.run([sys.executable,str(O/'seal-new.py'),'--flush'],check=True,stdout=f)
(O/'EVENTS-0450.jsonl').write_text('\n'.join(lines[n:])+'\n')
base=min(x['t'] for x in ev) if ev else 0
tickets=[]; files=set();newids={x['id'] for x in ev}
for t in sorted((Q/'inbox').iterdir()):
 if not t.is_file() or t.suffix not in ['.json','.superseded','.withdrawn']:continue
 try:j=json.loads(t.read_text())
 except Exception:continue
 if not isinstance(j,dict) or 'stage' not in j or 'module' not in j:continue
 st=Path(j['stage']);m=j['module'];res=Q/'log'/f'{t.stem}.result.json'
 if t.stem not in newids and t.stat().st_mtime<base:continue
 if t.stem not in newids and res.exists() and json.loads(res.read_text()).get('t',0)<base:continue
 rr=json.loads(res.read_text()) if res.exists() else {'status':'not-dispatched'}
 tickets.append({'ticket':str(t.relative_to(R)),**rr,'module':m,'stage':str(st.relative_to(R))})
 files.add(t)
 for ext in ('result.json','log'):
  f=Q/'log'/f'{t.stem}.{ext}'
  if f.is_file():files.add(f)
 # Failed/pending source, logs, no unaccepted object.
 if rr.get('status') not in ('accepted','already-accepted'):
  for ext in ('lean','audit-decls','strict.log','kernel.log','guard.tsv'):
   f=st/f'{m}.{ext}'
   if f.is_file() and f.stat().st_size<2_000_000:files.add(f)
# Include small exact restart scripts, lane notes and manifests; omit provider objects covered by seals and exact root archive.
for folder in ('h3-root-0450','h3-scope-0450','h3-early-0450','h3-xinput-0450','h3-xhall-0450','h3-band-0450'):
 p=R/folder
 if not p.exists():continue
 for f in p.rglob('*'):
  if not f.is_file() or f.is_symlink() or any(k in f.parts for k in ('objects','CRetained','DRetained','FreshFinal','E95Boundary','extra','E95OriginalPlan','E95UnorderedSources','E95Failures','E95Stage')) or f.stat().st_size>2_000_000 or f.stat().st_mtime<base:continue
  if f.suffix in ('.py','.sh','.npz','.txt','.md','.json','.tsv','.lean','.audit-decls') or 'CANDIDATE' in f.name or 'STATUS-0450' in f.name or '0450-SHA' in f.name or 'CANONICAL-13' in f.name or 'ASSEMBLY' in f.name or ('0450' in f.name and f.suffix in ('.json','.tsv','.md','.log','.lean','.audit-decls')):
   if f.suffix!='.olean' and f.name not in ('ACTUAL-FINAL-CLOSURE.tsv','ACTUAL-FINAL-COMPANIONS.tsv'):files.add(f)
(O/'TICKET-STATUS-0450.json').write_text(json.dumps(tickets,ensure_ascii=False,indent=2)+'\n')
files.update(f for f in (R/'h3-band-0450').glob('*.json') if f.is_file() and f.stat().st_size<2_000_000)
files.update(f for f in (R/'h3-band-0450').glob('*.md') if f.is_file())
files.update(f for f in (R/'h3-band-0450').glob('*PLANNED*.tsv') if f.is_file())
files.update(f for f in (R/'h3-band-0450').glob('*exclusive.tsv') if f.is_file())
files.update(f for f in (R/'h3-scope-0450/SELECTOR-RECEIPTS').glob('*') if f.is_file())
with tarfile.open(O/'RESUME-0450.tar.gz','w:gz',compresslevel=6) as t:
 for f in sorted(files):
  if f.is_file() and f.is_relative_to(R):t.add(f,arcname=f.relative_to(R))
rows=list(csv.DictReader((P/'METRICS.tsv').open(),delimiter='\t'))
summary=['Paired receipts (distinct new sealed, not proof percentage): '+str(len(rows))]
for k in ('strict','audit','kernel'):
 valid=[r for r in rows if r[k+'_s'] and r[k+'_peak_kib']]
 summary.append(f'{k}: sum {sum(float(r[k+"_s"]) for r in valid):.3f} s; peak {max((int(r[k+"_peak_kib"]) for r in valid),default=0)} KiB')
summary+=['new dispatcher result counts '+str(dict(collections.Counter(x['status'] for x in ev if x['status']!='dispatched'))),'all hold event sum %.3fs, external wait event sum %.3fs; not wall clock'%(sum(x.get('hold_s',0) for x in ev),sum(x.get('external_wait_s',0) for x in ev)),'first-to-last event elapsed %.3fs'%(max(x['t'] for x in ev)-min(x['t'] for x in ev)) if ev else 'no new events']
(O/'MEASURED-SUMMARY.txt').write_text('\n'.join(summary)+'\n')
texts=[]
for rr in rows:
 m=rr['module'];srcs=list((P/'Verified').rglob(m+'.lean'))
 if len(srcs)==1:texts.append('\n=== '+m+' SHA '+rr['source_sha256']+' ===\n'+srcs[0].read_text())
(P/'Audit/DECLARATION-TYPES.txt').write_text('\n'.join(texts))
def parts(f):
 b=f.read_bytes()
 if len(b)<=92000:return [f.relative_to(P).as_posix()]
 a=[];r=[]
 for j in range(0,len(b),92000):
  x=f.with_name(f.name+f'.part-{j//92000:02}');x.write_bytes(b[j:j+92000]);rel=x.relative_to(P).as_posix();a.append(rel);r.append(f'{hashlib.sha256(x.read_bytes()).hexdigest()}  {rel}')
 x=f.with_name(f.name+'.parts.sha256');x.write_text('\n'.join(r)+'\n');a.append(x.relative_to(P).as_posix());return a
paths=(O/'batch-final.paths').read_text().splitlines()
for f in [P/'STATUS.ja.md',P/'METRICS.tsv',P/'CHECKPOINTS.tsv',*sorted((P/'Audit').glob('*')),P/'OfficialReplay/NEXT.ja.md',P/'OfficialReplay/NEW-OFFICIAL-ROOT.lean',P/'OfficialReplay/P30-EXACT-DELTA.tar.gz',P/'OfficialReplay/P31-EXACT-DELTA.tar.gz',P/'OfficialReplay/P32-EXACT-DELTA.tar.gz',O/'EVENTS-0450.jsonl',O/'TICKET-STATUS-0450.json',O/'RESUME-0450.tar.gz',O/'MEASURED-SUMMARY.txt',O/'CONSTRAINTS.ja.md',O/'REMOTE-READBACK-0450.jsonl',O/'USER-INSTRUCTION-0450.txt',O/'finalize0450.py',O/'E95-RESUME-0450.tar.gz',O/'E95-PROGRESS.tsv',O/'E95-STATS.txt',O/'seal-new.py',O/'make-seal.py',P/'build-receipt-index.py']:
 if f.is_file() and '.part-' not in f.name and not f.name.endswith('.parts.sha256'):paths+=parts(f)
allpaths=set(paths)
for f in [*O.glob('batch-*.paths'),*O.glob('*-archive.paths')]:allpaths.update(f.read_text().splitlines())
mf=P/'FINAL-SAVED-SHA256SUMS'
mf.write_text(''.join(f'{hashlib.sha256((P/f).read_bytes()).hexdigest()}  {f}\n' for f in sorted(allpaths)))
paths+=parts(mf)
if (O/'roots-archive.paths').is_file():
 paths=[x for x in paths if x not in set((O/'roots-archive.paths').read_text().splitlines()) or x in ('OfficialReplay/NEXT.ja.md','OfficialReplay/NEW-OFFICIAL-ROOT.lean')]
(O/'final-publish.paths').write_text('\n'.join(sorted(set(paths)))+'\n')
print('\n'.join(summary));print('FINAL PATHS',len(set(paths)),'MANIFEST',len(allpaths))
