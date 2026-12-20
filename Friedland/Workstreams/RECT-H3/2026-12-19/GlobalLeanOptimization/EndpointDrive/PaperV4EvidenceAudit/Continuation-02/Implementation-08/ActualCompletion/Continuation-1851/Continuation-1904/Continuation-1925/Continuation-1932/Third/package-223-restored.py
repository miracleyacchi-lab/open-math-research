from pathlib import Path as P
from hashlib import sha256
import subprocess
w=P(__file__).resolve().parent;s=w/'src';obj=w/'obj'
original=(w/'order-223.txt').read_text().splitlines()
skip={f'ThirdAllocA15B{i}' for i in range(3)}|{'ThirdFiniteAllocationGridLatestNext'}
mods=[m for m in original if m not in skip]+(w/'order-223-split.txt').read_text().splitlines()+['ThirdHistoricalNegative387RestoredClosed']
f=['generate-legacy-split.py','SPLIT-IDENTITY.tsv','SHA256-SOURCE-223','SHA256-RESTORE','restore-missing.sh','order-223.txt','order-223-split.txt','replay-closing387-restored.sh','RESTORE-223-SPLIT.log','INTEGRATION-387-RESTORED.log']
for m in mods:
 for rel in [f'src/{m}.lean',f'obj/{m}.olean']:
  if not (w/rel).is_file():raise SystemExit('missing '+rel)
  f.append(rel)
 p=f'log/{m}.build.log'
 if (w/p).is_file(): f.append(p)
for m in sorted(skip):f.append(f'src/{m}.lean')
if not (w/'INTEGRATION-387-RESTORED.log').read_text().startswith('sealed '):raise SystemExit('final seal not present')
p=w/'LEGACY-223-CACHE-SHA256'
p.write_text(''.join(f'{sha256((w/x).read_bytes()).hexdigest()}  {x}\n' for x in f))
o=w/'third-legacy223-closed-pinned.tar.zst'
subprocess.run(['tar','--zstd','-cf',str(o),*f,p.name],cwd=w,check=True)
print(o,len(mods),o.stat().st_size,sha256(o.read_bytes()).hexdigest())
