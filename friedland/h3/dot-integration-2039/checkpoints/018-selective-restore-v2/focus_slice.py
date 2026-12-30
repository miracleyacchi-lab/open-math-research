"""Extract actual graph reachable from requested seed modules, with incomplete-frontier accounting."""
from pathlib import Path
import json,sys
m=json.load(Path(sys.argv[1]).open());g=m['project'];stdall=set(m['stdlib_direct']);q=sys.argv[2:];seen=set();std=set();leaves=set()
while q:
 n=q.pop()
 if n in seen or n in std:continue
 if n in stdall:std.add(n);continue
 seen.add(n)
 if n in g:q.extend(g[n]['imports'])
 else:leaves.add(n)
x={'roots':m['roots'],'project':{n:g[n] for n in sorted(seen-leaves)},'unknown_project':sorted(leaves),'stdlib_direct':sorted(std),'missing_stdlib_direct':sorted(set(m['missing_stdlib_direct'])&std),'note':'Exact reachable serialized-header subgraph only; does not establish formal proof verification'}
print(json.dumps(x,indent=2))
