from pathlib import Path
import hashlib,json
from split_case import work
sha={p:h for l in Path('SHA256SUMS').read_text().splitlines() for h,p in [l.split('  ')]}
for c in json.loads(Path('cases.json').read_text()):
 p='Tail9' if c==56 else f'Tail9C{c}'
 parts=[f for f in sha if f.startswith(p) and f.endswith('.lean')]
 if not all(Path(f).exists() for f in parts):work(c)
 for f in parts:assert hashlib.sha256(Path(f).read_bytes()).hexdigest()==sha[f],f
print('PASS literal Lean shard regeneration')
