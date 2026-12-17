"""Verify scope identity, not the geometry, of the pinned compact Lean catalog."""
from pathlib import Path
import hashlib,re,sys
raw=Path(sys.argv[1]).read_bytes()
assert hashlib.sha256(raw).hexdigest()=="24ab896730b55e2387a0dcbb589bf118856030c15be593d71dd5b97f631efcb6"
mask={(int(l.split()[0]),int(l.split()[1])) for l in raw.decode().splitlines()}
s=Path(sys.argv[2]).read_text()
runs=[tuple(map(int,t)) for t in re.findall(r'⟨(\d+),(\d+),(\d+),(\d+),\[',s)]
exp=[(a,2*m-p) for a,p,l,u in runs for m in range(l,u+1)]
assert len(runs)==106 and len(exp)==len(set(exp))==len(mask)==7995
assert set(exp)==mask
print('106 exact runs; 7,995 distinct pairs; no missing or additional catalog key')
