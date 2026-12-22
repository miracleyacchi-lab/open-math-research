from pathlib import Path
import hashlib,tarfile,json,csv,shutil,subprocess
R=Path.cwd(); P=R/'h3-publish-2159';Q=R/'h3-dispatch-2159';out=P/'Operations';
assert (Q/'STOP').exists(); E=[json.loads(x) for x in (Q/'events.jsonl').read_text().splitlines()];d={x['id'] for x in E if x['status']!='dispatched'}; assert not {x['id']for x in E if x['status']=='dispatched'}-d
subprocess.run(['python3',str(out/'snapshot-resume.py'),str(Q),str(out/'Resume')],check=True)
for name in ['EVENTS.jsonl','TICKET-STATUS.json','QUEUE-SUMMARY.json']:
 shutil.copy2(out/'Resume'/name,out/name)
# Preserve exact held/unstarted tickets, scripts and never count them as accepted.
with tarfile.open(out/'REPLAY-SCRIPTS-AND-HELD.tar.gz','w:gz',compresslevel=5) as t:
 for f in sorted((Q/'inbox').iterdir()):
  if f.is_file() and f.stat().st_size<1000000:t.add(f,arcname=str(f.relative_to(R)))
 for base in ['h3-root-2159','h3-scope-2159','h3-common-2159','h3-hall-2159','h3-g9-2159','h3-recover-2159','h3-link-2159']:
  d=R/base
  for f in sorted(d.rglob('*')):
   if not f.is_file() or f.is_symlink() or 'objects' in f.parts or '.git' in f.parts:continue
   if (f.suffix in ('.py','.md','.json') and f.stat().st_size < 2_000_000) or f.name.endswith(('.src.txt','.imports.json','.lean.r1-failed','.lean.r2-failed','.lean.old-route','.strict.log.r1-failed','.strict.log.r2-failed')) or (any('.r'+str(i)+'.' in f.name for i in range(1,5)) and f.suffix in ('.lean','.log','.tsv')) or f.name in ['STATUS.ja.md','STATUS-1858-FIRSTAXIS.md','SOURCE-SHA256SUMS','ACCEPTANCE.tsv','QUEUE.tsv','QUEUE-1858.tsv','FIRSTAXES-ADJACENT-2033.md','STATUS-2033-FIRSTAXIS.md','ACCEPTANCE-2033.tsv']:
    t.add(f,arcname=str(f.relative_to(R)))
 for d in [R/'h3-root-2159/RosterBound',R/'h3-root-2159/QuotaBox',R/'h3-root-2159/RosterCycle',R/'h3-root-2159/MassNative']:
  for f in d.glob('*.lean'):t.add(f,arcname=str(f.relative_to(R)))
 # Retain source-only candidates that have no ticket yet, without treating them as accepted.
 for d in [R/'h3-recover-2159/OddTailPhysical',R/'h3-root-2159/Scope91725P14']:
  for f in sorted(d.glob('*.lean')):
   if not f.with_suffix('.accepted').exists():t.add(f,arcname=str(f.relative_to(R)))
# exact text summary and large files all split per connector limit
subprocess.run(['python3',str(out/'finalize-metrics.py')],check=True,stdout=(out/'MEASURED-SUMMARY.txt').open('w'))
files=[]
for p in [out/'REPLAY-SCRIPTS-AND-HELD.tar.gz',*sorted((out/'Resume').glob('*.tar.gz')),out/'EVENTS.jsonl',out/'TICKET-STATUS.json',P/'METRICS.tsv',P/'CHECKPOINTS.tsv']:
 if p.stat().st_size<=92000:
  files.append(p.relative_to(P).as_posix());continue
 b=p.read_bytes();rows=[]
 for j in range(0,len(b),92000):
  f=p.with_name(p.name+f'.part-{j//92000:02}');f.write_bytes(b[j:j+92000]);rel=f.relative_to(P).as_posix();files.append(rel);rows.append(f'{hashlib.sha256(f.read_bytes()).hexdigest()}  {rel}')
 m=p.with_name(p.name+'.parts.sha256');m.write_text('\n'.join(rows)+'\n');files.append(m.relative_to(P).as_posix())
files+=['Operations/MEASURED-SUMMARY.txt','Operations/QUEUE-SUMMARY.json','STATUS.ja.md','Audit/RESIDUAL-13-LATEST.ja.md','OfficialReplay/NEXT.ja.md','Operations/final-archive.py']
(out/'final-meta.paths').write_text('\n'.join(files)+'\n')
print('Final metadata file count:',len(files))
