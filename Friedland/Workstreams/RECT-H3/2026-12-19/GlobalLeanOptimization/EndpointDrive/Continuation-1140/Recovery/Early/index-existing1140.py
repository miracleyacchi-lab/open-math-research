"""Read only already present research archives; no fetch and no Lean launch."""
from pathlib import Path
import hashlib, os, subprocess, tarfile, sys
os.nice(19)
r=Path.cwd(); d=r/'h3-early-1140'
names={line.split('\t')[1] for line in (d/'EXACT-CHAIN.tsv').read_text().splitlines()} | {'CenteredCacheAudit'}
targets={n+'.olean' for n in names}
openidx=(d/'ARCHIVE-READBACK.tsv').open('w',buffering=1)
accepted=(d/'ARCHIVE-CANDIDATES.tsv').open('w',buffering=1);repeated={}
openidx.write('relative_archive\tsize\tarchive_sha256\tstatus\tmatching_paths\n')
accepted.write('module\trelative_archive\tmember\tsha256\n')
files=sorted(set(f for q in r.glob('h3*') if q.is_dir() for f in q.rglob('*') if f.is_file() and f.name.endswith(('.tar.gz','.tgz','.tar.zst'))),key=lambda p:p.stat().st_size)
for f in files:
 dest=f.relative_to(r); sz=f.stat().st_size
 matches=[]
 try:
  with f.open('rb') as inpf:s=hashlib.file_digest(inpf,'sha256').hexdigest()
  if s in repeated:
   openidx.write(f'{dest}\t{sz}\t{s}\tduplicate:{repeated[s]}\t\n')
   continue
  repeated[s]=dest
  if f.name.endswith('zst'):
   process=subprocess.Popen(['zstd','-qdc','--',str(f)],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
   tf=tarfile.open(fileobj=process.stdout,mode='r|')
  else:
   process=None; tf=tarfile.open(f,mode='r|gz')
  with tf:
   for m in tf:
    if not m.isfile():continue
    n=Path(m.name).name
    if n not in targets: continue
    sha=hashlib.sha256(tf.extractfile(m).read()).hexdigest()
    matches.append(m.name)
    accepted.write(f'{n.removesuffix(".olean")}\t{dest}\t{m.name}\t{sha}\n')
  if process:
   process.stdout.close()
   process.wait()
  openidx.write(f'{dest}\t{sz}\t{s}\tscanned\t{";".join(matches)}\n')
 except (FileNotFoundError,tarfile.TarError,OSError) as e:
  openidx.write(f'{dest}\t{sz}\t-\tread-error:{type(e).__name__}\t\n')
print('scanned',len(repeated),'unique archives',flush=True)
