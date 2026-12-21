from pathlib import Path
from hashlib import file_digest
import os,shutil
w=Path.cwd(); b=w.parent
bases=[w/'delta-regular',w/'k-regular']+[Path(x) for x in (b/'h3-general-2232/K-LEAN-PATH').read_text().strip().split(':') if x]
d=w/'merged-k-regular';d.mkdir(exist_ok=True)
def hash(p):
 with p.open('rb') as f:return file_digest(f,'sha256').hexdigest()
rows=[]
for base in bases:
 for s in sorted(base.rglob('*')):
  if not(s.name.endswith(('.olean','.olean.private','.olean.server')) and s.is_file()):continue
  rel=s.relative_to(base); dst=d/rel
  if dst.is_file():continue
  actual=s.resolve()
  dst.parent.mkdir(parents=True,exist_ok=True)
  try:
   os.link(actual,dst)
   assert os.path.samefile(actual,dst)
  except OSError:
   shutil.copyfile(actual,dst)
   assert hash(actual)==hash(dst)
  assert dst.is_file() and not dst.is_symlink()
  rows.append((str(rel),str(actual),str(dst.stat().st_size)))
assert (d/'Mathlib/Data/Fintype/Sigma.olean').is_file()
assert hash(d/'Coverage.olean')=='1934c9ab8dcd0b4fa7c88afd2a62e5d1e4cef8ecc0598c2abd399ef13410445c'
assert (d/'G29PackedProductRow.olean').is_file()
(w/'MERGED-K-PROVENANCE.tsv').write_text(''.join('\t'.join(r)+'\n' for r in rows))
print(len(rows),'merged regular entries; pinned thin Coverage and Mathlib/Sigma present')
