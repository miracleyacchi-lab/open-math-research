import json,sys
from pathlib import Path
M=Path(sys.argv[1]);m=json.load(M.open());g=m['project'];std=set(m['stdlib_direct']);q=sys.argv[2:];seen=set();leaves=set()
while q:
 n=q.pop()
 if n in seen or n in std:continue
 seen.add(n)
 if n in g:q.extend(g[n]['imports'])
 else:leaves.add(n)
print(*sorted(leaves))
