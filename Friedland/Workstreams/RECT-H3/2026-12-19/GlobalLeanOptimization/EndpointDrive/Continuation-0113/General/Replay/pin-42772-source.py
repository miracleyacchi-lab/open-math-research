"""Confirm the existing source split preserves every declaration. No Lean call."""
from pathlib import Path
import hashlib, re, sys
root=Path(sys.argv[1])
src=root/'h3-old-wave11-2342/F42772-checked-gf5'
parts=root/'h3-d2-0027/GF5-42772-data'
def decls(p):
    s=p.read_bytes()
    assert b'namespace RectangularH3.Packed5.GF5ShardF42772\nset_option maxRecDepth 16384\nset_option maxHeartbeats 96000000\n' in s
    raw=s[:s.rindex(b'end RectangularH3.Packed5.GF5ShardF42772')]
    starts=[m.start() for m in re.finditer(rb'^def ',raw,re.M)]
    return [raw[i:j].rstrip(b'\n') for i,j in zip(starts,starts[1:]+[len(raw)])]
base='GF5ShardF42772Data'
whole=src/(base+'.lean')
lst=(parts/(base+'.modules')).read_text().splitlines()
assert lst[-1]==base
assert (parts/(base+'.lean')).read_text().splitlines()==['import '+m for m in lst[:-1]]
split=[parts/(m+'.lean') for m in lst[:-1]]
a=decls(whole)
b=[d for f in split for d in decls(f)]
assert a==b
print('declarations with identical bodies and order:',len(a))
print('split count:',len(split),'; Lean strict/kernel: not run')
for p in [whole,parts/(base+'.lean'),*split,src/'GF5ShardF42772Grid.lean',src/'replay.modules']:
    print(hashlib.sha256(p.read_bytes()).hexdigest(),p.relative_to(root))
