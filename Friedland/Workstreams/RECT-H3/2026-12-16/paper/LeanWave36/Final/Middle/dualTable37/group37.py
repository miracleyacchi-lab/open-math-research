"""Keep one checked small module; collate later independent checks, not larger goals."""
from pathlib import Path as P
import sys
dest=P(sys.argv[1])
old=(dest/'Early37DualTable.order').read_text().split()
assert len(old)==25
order=[old[0]] # 130 retained
old=old[1:-1]
for a in range(13,25,2):
    members=[n for n in old if a<=int(n[-3:-1])<=a+1]
    grouped='Early37DualGrouped'+str(a)
    order.append(grouped)
    code='import Early37DualRows\n'+''.join((dest/(m+'.lean')).read_text().split('\n',1)[1] for m in members)
    (dest/(grouped+'.lean')).write_text(code)
code=''.join('import '+n+'\n' for n in order)
code+='namespace'+(dest/'Early37DualTable.lean').read_text().split('namespace',1)[1]
order.append('Early37DualJoined')
(dest/'Early37DualJoined.lean').write_text(code)
(dest/'Early37DualJoined.order').write_text(''.join(n+'\n' for n in order))
