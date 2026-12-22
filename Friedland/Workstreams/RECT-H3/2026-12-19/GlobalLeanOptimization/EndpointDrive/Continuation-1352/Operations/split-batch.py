from pathlib import Path
import hashlib, sys
d=Path('h3-publish-1352')
for name in sys.argv[1:]:
 src=d/'Seals'/f'{name}.tar.gz';out=d/'Seals'/f'{name}.parts.sha256'
 with src.open('rb') as f,out.open('w') as w:
  i=0
  while (b:=f.read(96000)):
   p=Path(str(src)+f'.part-{i:02}');p.write_bytes(b);w.write(f'{hashlib.sha256(b).hexdigest()}  {p.relative_to(d)}\n');i+=1
 print(out.relative_to(d))
 for p in sorted(src.parent.glob(src.name+'.part-*')):print(p.relative_to(d))
