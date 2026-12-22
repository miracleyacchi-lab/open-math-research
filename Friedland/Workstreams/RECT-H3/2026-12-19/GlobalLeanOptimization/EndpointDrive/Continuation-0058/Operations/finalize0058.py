from pathlib import Path
import subprocess,sys,hashlib,tarfile,json,csv,collections,shutil
R=Path.cwd();P=R/'h3-publish-0058';O=P/'Operations';Q=R/'h3-dispatch-2159'
assert (Q/'STOP').exists()
n=int((R/'h3-root-0058/BASE-EVENT-COUNT').read_text().split()[0])
lines=(Q/'events.jsonl').read_text().splitlines(); ev=[json.loads(x) for x in lines[n:]]
assert not {x['id'] for x in ev if x['status']=='dispatched'}-{x['id'] for x in ev if x['status']!='dispatched'}
with (O/'batch-final.paths').open('w') as f:subprocess.run([sys.executable,str(O/'seal-new.py'),'--flush'],check=True,stdout=f)
(O/'EVENTS-0058.jsonl').write_text('\n'.join(lines[n:])+'\n')
base=json.loads(lines[n])['t'] if ev else 0
tickets=[]; files=set()
newids={x['id'] for x in ev}
for t in sorted((Q/'inbox').iterdir()):
 if not t.is_file() or t.suffix not in ['.json','.superseded','.withdrawn']:continue
 try:j=json.loads(t.read_text())
 except Exception:continue
 if not isinstance(j,dict) or 'stage' not in j or 'module' not in j:continue
 st=Path(j['stage']);m=j['module'];res=Q/'log'/f'{t.stem}.result.json'
 # retain all new tickets including old pending handled this round, as well as current unstarted originals.
 if t.stem not in newids and res.exists() and t.stat().st_mtime<base:continue
 if t.stem not in newids and res.exists(): 
  rr=json.loads(res.read_text())
  if rr.get('t',0)<base:continue
 else:rr=json.loads(res.read_text()) if res.exists() else {'status':'not-dispatched'}
 tickets.append({'ticket':str(t.relative_to(R)),**rr,'module':m,'stage':str(st.relative_to(R))})
 files.add(t)
 for ext in ('result.json','log'):
  f=Q/'log'/f'{t.stem}.{ext}'
  if f.is_file():files.add(f)
 # accepted source/object/log fully preserved by paired seals, only include unfinished actual source/log and descriptors.
 if rr.get('status') not in ('accepted','already-accepted'):
  for ext in ('lean','audit-decls','strict.log','kernel.log','guard.tsv'):
   f=st/f'{m}.{ext}'
   if f.is_file() and f.stat().st_size<2_000_000:files.add(f)
# save diagnostic earlier versions and restart scripts, NOT entire old tree
for folder in ('h3-root-0058','h3-root-0013','h3-root-2333','h3-link-2159','h3-scope-2159','h3-common-2159','h3-g9-2159','h3-g9-2333','h3-hall-2159','h3-link-0013','h3-g9-0013','h3-common-0013','h3-scope-0013','h3-scope-0058','h3-g9-0058','h3-common-0058','h3-link-0058','h3-hall-0058'):
 for f in (R/folder).rglob('*'):
  if not f.is_file() or f.is_symlink() or 'objects' in f.parts or f.stat().st_mtime<base or f.stat().st_size>2_000_000:continue
  if f.name.endswith(('0058.py','0058.sh','STATUS-0058.ja.md','0013.py','0013.sh','2333.py','2333.sh','STATUS-2333.ja.md','STATUS-0013.ja.md','2333-TELEM.tsv','2333-SHA256SUMS')) or 'Diagnostic-' in str(f) or (f.suffix=='.py' and any(x in f.parts for x in ('h3-root-0058','h3-scope-0058','h3-g9-0058','h3-root-0013','h3-link-0013','h3-g9-0013'))) or (any(x in f.parts for x in ('h3-g9-2333','h3-g9-0013')) and (f.name.endswith('.held-ticket.json') or f.name.endswith('PairedLocalAndPendingScope.tar.gz'))) or (f.suffix=='.lean' and (any(x in f.parts for x in ('h3-root-0058','h3-root-0013','h3-root-2333','h3-g9-2333','h3-g9-0013','h3-link-0013','h3-common-0013'))) and not f.with_suffix('.accepted').exists()):
   files.add(f)
(O/'TICKET-STATUS-0058.json').write_text(json.dumps(tickets,ensure_ascii=False,indent=2)+'\n')
with tarfile.open(O/'RESUME-0058.tar.gz','w:gz',compresslevel=5) as t:
 for f in sorted(files):
  if f.is_file() and f.is_relative_to(R):t.add(f,arcname=f.relative_to(R))
rows=list(csv.DictReader((P/'METRICS.tsv').open(),delimiter='\t'))
summary=['Paired receipts (distinct, not proof percentage): '+str(len(rows))]
for k in ('strict','audit','kernel'):
 valid=[r for r in rows if r[k+'_s'] and r[k+'_peak_kib']]
 summary.append(f'{k}: sum {sum(float(r[k+"_s"]) for r in valid):.3f} s; peak {max((int(r[k+"_peak_kib"]) for r in valid),default=0)} KiB')
summary+=['new dispatcher result counts '+str(dict(collections.Counter(x['status'] for x in ev if x['status']!='dispatched'))),
          'all hold event sum %.3fs, external wait event sum %.3fs; not wall clock'%(sum(x.get('hold_s',0) for x in ev),sum(x.get('external_wait_s',0) for x in ev)),
          'first-to-last event elapsed %.3fs'%(max(x['t'] for x in ev)-min(x['t'] for x in ev))]
(O/'MEASURED-SUMMARY.txt').write_text('\n'.join(summary)+'\n')
# exact full source for relevant final declarations, rather than lossy type truncation
texts=[]
for r in rows:
 m=r['module']
 if not any(x in m for x in ('OddSeven','FirstAxis','Replay','Compact','Early','FirstAxis','Outer','DeficitRoute','ReducedLeaf','FirstSix','Band91Window','Band91Block','Band91All','Band91Live','Band91Cut') ) and not m.startswith('X2'):continue
 if ('Band91Window' in m and 'Carry' not in m) or 'BandCompact' in m:continue
 sources=list((P/'Verified').rglob(m+'.lean'))
 if len(sources)==1:texts.append('\n=== '+m+' SHA '+r['source_sha256']+' ===\n'+sources[0].read_text())
(P/'Audit/DECLARATION-TYPES.txt').write_text('\n'.join(texts))
def parts(f):
 raw=f.read_bytes()
 if len(raw)<=92000:return [f.relative_to(P).as_posix()]
 a=[];r=[]
 for j in range(0,len(raw),92000):
  x=f.with_name(f.name+f'.part-{j//92000:02}');x.write_bytes(raw[j:j+92000]);rel=x.relative_to(P).as_posix();a.append(rel);r.append(f'{hashlib.sha256(x.read_bytes()).hexdigest()}  {rel}')
 x=f.with_name(f.name+'.parts.sha256');x.write_text('\n'.join(r)+'\n');a.append(x.relative_to(P).as_posix());return a
paths=(O/'batch-final.paths').read_text().splitlines()
for f in [P/'STATUS.ja.md', P/'METRICS.tsv',P/'CHECKPOINTS.tsv',*sorted((P/'Audit').glob('*')),P/'OfficialReplay/NEXT.ja.md',P/'OfficialReplay/NEW-OFFICIAL-ROOT.lean',P/'OfficialReplay/P22-PARENT-MANIFEST.sha256',P/'OfficialReplay/P22-PARENT.json',P/'OfficialReplay/P22-RESULT.md',O/'EVENTS-0058.jsonl',O/'TICKET-STATUS-0058.json',O/'RESUME-0058.tar.gz',O/'MEASURED-SUMMARY.txt',O/'REMOTE-READBACK-0058.json',O/'ALT-P22-0058-DELTA.tar.gz',O/'BAND-COMPACT-RESUME-0058.tar.gz',O/'BAND-PRE-BINARY-HEADERS-0013.tar.gz',O/'BAND-NATIVE-PREFLIGHT-0013.tar.gz',O/'finalize0058.py',O/'update-final-status0058.py',O/'report-prepare0058.py',O/'seal-new.py',O/'make-seal.py',P/'build-receipt-index.py']:
 if f.is_file() and '.part-' not in f.name and not f.name.endswith('.parts.sha256'):paths+=parts(f)
allpaths=set(paths)
for f in [*O.glob('batch-*.paths'),*O.glob('*-archive.paths'),*(P/'OfficialReplay').glob('p*-root-archive.paths')]:allpaths.update(f.read_text().splitlines())
mf=P/'FINAL-SAVED-SHA256SUMS'
mf.write_text(''.join(f'{hashlib.sha256((P/f).read_bytes()).hexdigest()}  {f}\n' for f in sorted(allpaths)))
paths+=parts(mf)
(O/'final-publish.paths').write_text('\n'.join(sorted(set(paths)))+'\n')
print('\n'.join(summary))
print('FINAL PATHS',len(set(paths)),'MANIFEST',len(allpaths))
