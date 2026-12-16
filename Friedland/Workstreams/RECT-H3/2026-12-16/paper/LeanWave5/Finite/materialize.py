from pathlib import Path
import json,hashlib
from generate import write_one
import quotient_render
p=Path('.')
sha={n:h for line in (p/'SHA256SUMS').read_text().splitlines() for h,n in [line.split('  ')]}
for f in sorted(p.glob('wit-*.json')):
 a,b,c=map(int,f.stem.split('-')[1:])
 if a==5:
  target=f'GF2Data{a}_{b}_{c}.lean'
  if not (p/target).exists():write_one(a,b,c,json.loads(f.read_text()))
 else:
  target=f'QuotGF2Data{a}_{b}_{c}.lean'
  if not (p/target).exists():quotient_render.generate(a,b,c)
 assert hashlib.sha256((p/target).read_bytes()).hexdigest()==sha[target]
print('PASS materialized certificate digests')
