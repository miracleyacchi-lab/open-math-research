from pathlib import Path
from urllib.request import urlretrieve
import re,sys
B=Path(sys.argv[1]); S=B/'h3-spine-2247'
pin=sys.argv[2]
prefix=f'https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/{pin}/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2348/StagedSpine/'
seen=set()
def visit(m):
    if m in seen or m.startswith('Mathlib.') or any((p/f'{m}.olean').is_file() for p in (S/'obj',B/'h3-shared-spine-arithmetic/obj',B/'h3-band-rehydrate/obj')):return
    seen.add(m)
    f=S/f'{m}.lean'
    if not f.exists():
        t=S/f'{m}.incoming.lean'
        urlretrieve(prefix+f'{m}.lean',t)
        t.rename(f)
    for dep in re.findall(r'^import +([\w.]+)',f.read_text(),re.M):visit(dep)
    print(m,flush=True)
for m in sys.argv[3:]:visit(m)
