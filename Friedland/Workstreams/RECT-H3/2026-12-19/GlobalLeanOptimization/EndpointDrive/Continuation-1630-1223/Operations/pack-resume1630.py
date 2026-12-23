from pathlib import Path
import tarfile,io,hashlib,shutil,sys,os
P=Path('h3-publish-1630-1223'); selected=set();root=Path('.')
# Preserve new draft and exact recovery metadata, not duplicate earlier archives or new accepted objects.
for n in ['h3-xinput-1630/Drafts','h3-xinput-1630/L2-FullExit0','h3-xinput-1630/L2-OriginalGeneric0','h3-xinput-1630/Recovery','h3-xalloc-1630/Report','h3-small-1630','h3-four-1630/Report','h3-early-1630-1223/Draft','h3-early-1630-1223/Numeric']:
 d=Path(n)
 for f in d.rglob('*'):
  if not f.is_file():continue
  if f.suffix in ('.olean','.ir','.gz','.b64','.zip') or any(s in f.name for s in ['.part-','.part00']):continue
  if str(f).startswith('h3-small-1630/Recovery/') or str(f).startswith('h3-small-1630/LegacyRebuilt/'):continue
  if f.stat().st_size>5_000_000:continue
  selected.add(f)
for stage in ['h3-xalloc-1630','h3-four-1630','h3-root-1630','h3-early-1630-1223/Check']:
 d=Path(stage)
 for f in d.rglob('*'):
  if not f.is_file():continue
  if any(x in f.parts for x in ('Recovery','FRecovered','Resume','Seals','Report')):continue
  if f.suffix in ('.olean','.ir','.gz','.b64','.zip') or '.part-' in f.name or f.stat().st_size>5_000_000:continue
  if f.suffix in ('.lean','.log','.tsv','.json','.sh','.py','.txt','.audit-decls','.accepted') or f.name.endswith('LEAN-PATH'):selected.add(f)
for f in Path('h3-recovery-1630').glob('F-*-inputs.tsv'):selected.add(f)
for n in ('F-recovery.log','F-width-recovery.log','F-exact-objects.txt','F-archive-paths.txt','mathlib-F-extra-targets.txt','legacy-rebuild.log','legacy-sources.txt','legacy-source-more.txt','legacy-order.txt','STD-LEAN-PATH','cache-targets.txt'):
 f=Path('h3-recovery-1630')/n
 if f.exists():selected.add(f)
for n in ['h3-small-1630/STATUS.ja.md','h3-early-1630-1223/STATUS.ja.md']:
 if Path(n).exists():selected.add(Path(n))
# accepted source/log already sealed; keep index rather than duplicating file bytes
sealed=set()
for l in (P/'Operations/SEALED-INDEX.tsv').read_text().splitlines():
 f=Path(l.split('\t')[0]);m=f.stem
 for n in ['.lean','.accepted','.strict.log','.kernel.log','.audit-decls','.guard.tsv']:sealed.add(f.parent/(m+n))
selected-=sealed
sealed_digests={hashlib.sha256(f.read_bytes()).hexdigest() for f in sealed if f.is_file()}
selected={f for f in selected if hashlib.sha256(f.read_bytes()).hexdigest() not in sealed_digests}
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode='w:gz') as t:
 for f in sorted(selected):t.add(f,arcname=str(f))
raw=buf.getvalue(); out=P/'Operations'; paths=[]; hashes=[]
for j in range(0,len(raw),230000):
 f=out/f'RESUME-1630.tar.gz.part-{j//230000:03d}';f.write_bytes(raw[j:j+230000]);z=str(f.relative_to(P));paths.append(z);hashes.append(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+z)
q=out/'RESUME-1630.parts.sha256';q.write_text('\n'.join(hashes)+'\n');paths.append(str(q.relative_to(P)))
q=out/'RESUME-1630-MEMBERS.sha256';q.write_text('\n'.join(hashlib.sha256(f.read_bytes()).hexdigest()+'  '+str(f) for f in sorted(selected))+'\n');paths.append(str(q.relative_to(P)))
print('files',len(selected),'archive bytes',len(raw),'parts',len(hashes),file=sys.stderr); print('\n'.join(paths))
