from pathlib import Path
import json,sys
g = int(sys.argv[1])
receipt=json.loads(Path('/tmp/h3-paired-general186/middle/PairedOrdinary186.json').read_text())
r=receipt['receivers'][g]
B=sum(any(t['combination'] for t in s['tickets']) for s in r['slots'])
S=len(r['slots']); K=r['K']
src=Path('close.template').read_text()
for k,v in dict(G=g,S=S,B=B,U=S-B,K=K,HEAD=131-S).items():
    src=src.replace('@'+k+'@',str(v))
Path(f'PairedOrdinaryClose{g}188.lean').write_text(src)
