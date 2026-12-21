"""Read-only proof dependency planner. Not a Lean receipt."""
from pathlib import Path
import re
W=Path('work')
P='GF5ShardF42772'
roots=['PhysicalRadialReadback0330','ActualRadialPair0330','PhysicalDonorReadback0330','ActualDonor0330','VG','VHG','VHS','VOwn','VQR','Grid']
roots=[P+n for n in roots]
seen={x.stem for x in W.glob('*.accepted')}
def visit(n, ordered, seen):
    if n in seen: return
    p=W/(n+'.lean')
    if not p.is_file(): raise RuntimeError('Unavailable staged source: '+n)
    for i in re.findall(r'^import (GF5ShardF42772\w*)',p.read_text(),re.M):
        visit(i, ordered, seen)
    seen.add(n)
    ordered.append(n)
for r in roots:
    ordered=[]
    visit(r,ordered,seen.copy())
    print(r,len(ordered),','.join(n[len(P):] for n in ordered))
