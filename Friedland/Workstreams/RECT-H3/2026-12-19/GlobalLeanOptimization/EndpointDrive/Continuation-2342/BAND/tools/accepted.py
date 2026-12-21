"""Audit receipts without reopening Lean; count disjoint physical cells."""
from pathlib import Path
import json, re, hashlib
p=Path(__file__).resolve().parent.parent
def check(f):
 xs=[]
 for e in f.read_text().splitlines():
  dig,n=e.split(maxsplit=1); n=n.lstrip('*')
  ff=p/n
  assert hashlib.sha256(ff.read_bytes()).hexdigest()==dig,(f,n)
  if ff.suffix in ('.strict','.kernel'):
   tx=ff.read_text()
   assert all(k not in tx for k in ('sorryAx','Lean.ofReduceBool','native_decide'))
   j=json.loads(tx.splitlines()[-1]); assert j['exit']==0
   xs.append((ff.suffix[1:],j))
 return dict(xs)
cells={(r,c) for r in list(range(42))+list(range(60,96)) for c in range(120)} | {(r,c) for r in range(42,60) for c in range(60)}
cells |= {(r,c) for r in range(96,98) for c in range(60)}
audit=[]
for q in sorted((p/'log').glob('*.accepted')):
 x=check(q)
 m=re.fullmatch(r'BandFolded(\d+)To(\d+)Mark(\d+)To(\d+)(?:1703|1759|1854|1920|2018|2123|2232|2258|2320|2342)Entry.accepted',q.name)
 if not m: continue
 a,b,c,d=map(int,m.groups())
 new={(r,j) for r in range(a,b) for j in range(c*10,d*10)
      }
 assert not cells.intersection(new),(q,cells.intersection(new))
 cells |= new
 raw=q.with_name(q.name.replace('Entry.accepted','.accepted'))
 ar=check(raw)
 audit.append(dict(module=q.stem,accepted_cells=len(new),rows=[a,b],marks=[c,d],
    strict=x['strict']['wallSeconds']+ar['strict']['wallSeconds'],
    independent=x['kernel']['wallSeconds']+ar['kernel']['wallSeconds']))
rows=[r for r in range(120) if all((r,c) in cells for c in range(120))]
joins=sorted(q.name.removesuffix('.accepted') for q in (p/'log').glob('BandRows*.accepted'))
canonical=set(range(42))|set(range(60,96))
for nm in joins:
    m=re.fullmatch(r'BandRows(\d+)To(\d+)(?:1703|1759|1854|1920|2018|2123|2232|2258|2320|2342)',nm)
    assert m is not None
    lo,hi=map(int,m.groups())
    canonical.update(range(lo,hi))
assert canonical.issubset(set(rows))
lower=set(canonical)|set(range(60))
for q in (p/'log').glob('BandLowerRows*.accepted'):
    check(q)
    m=re.fullmatch(r'BandLowerRows(\d+)To(\d+)(?:1828|1854|1920).accepted',q.name)
    lo,hi=map(int,m.groups())
    lower.update(range(lo,hi))
assert all((r,c) in cells for r in lower for c in range(r+1))
lower_count=sum(1 for r,c in cells if c<=r)
print(json.dumps(dict(canonical_rows=sorted(canonical),lower_rows=sorted(lower),lower_cells=lower_count,lower_unaccepted=7260-lower_count,physical_cells=len(cells),unaccepted=14400-len(cells),full_rows=rows,
    canonical_row_join_receipts=joins,physical_modules=audit),indent=2))
