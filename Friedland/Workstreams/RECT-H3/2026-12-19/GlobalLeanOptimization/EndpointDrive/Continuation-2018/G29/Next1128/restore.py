"""Run from the pinned H3 workspace root, with archive-manifest verification."""
from pathlib import Path
import hashlib,os,sys
payload=Path(sys.argv[1]).resolve(); out=Path('h3-publish-1920/G29/Next1128')
h=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
lines=[l.split() for l in (payload/'SHA256SUMS').read_text().splitlines()]
for digest, rel in lines:
 assert h(payload/rel)==digest, rel
for digest, rel in lines:
 a=out/rel
 if a.exists(): assert h(a)==digest, f'Existing file differs and will not be overwritten: {a}'
 else:
  a.parent.mkdir(parents=True,exist_ok=True)
  with a.open('xb') as f:f.write((payload/rel).read_bytes())
(out/'obj').mkdir(exist_ok=True); (out/'log').mkdir(exist_ok=True)
assert all(h(out/rel)==dig for dig,rel in lines)
print('Additive restore checked; require frozen1096 predecessor and normal Lean/guard configuration before run-all.sh.')
