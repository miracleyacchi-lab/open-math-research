"""Read-only endpoint identity audit; no rank, donor-mask, or packet check."""
import hashlib,json,re,sys
from pathlib import Path
expect="915dee5ebbab1a90805e3da207106a87a0e780119730ba94878f74bebcb29e81"
plan,source=sys.argv[1:]
data=Path(plan).read_bytes()
assert hashlib.sha256(data).hexdigest()==expect
rows=json.loads(data)['rows']
text=Path(source).read_text()
vs=[tuple(map(int,t.split(','))) for t in re.findall(r'^  ⟨⟨([\d,]+)⟩,\d+⟩',text,re.M)]
assert len(vs)==len(rows)==28
for d,v in zip(rows,vs):
 assert v[:10]==tuple(d[k] for k in ['a','parity','h','lo','hi','k','zlo','zhi','U1','U2'])
assert all((v[0],v[1]) < (w[0],w[1]) or (v[0],v[1]) == (w[0],w[1]) and v[4]<w[3]
  for v,w in zip(vs,vs[1:]))
assert sum(v[4]-v[3]+1 for v in vs)==95
print("Exactly 28 rows, 95 distinct widths by adjacent-endpoint ordering; no expansion or recheck of masks.")
