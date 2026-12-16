from pathlib import Path as P
import gzip,hashlib
for line in P('INPUT_SHA256').read_text().splitlines():
 h,f=line.split('  ')
 p=P(f)
 z=sorted(P('.').glob(f+'.gz.part-*'))
 raw=gzip.decompress(b''.join(t.read_bytes() for t in z)) if z else p.read_bytes()
 if hashlib.sha256(raw).hexdigest()!=h:raise ValueError(f)
 if z:
  if p.exists() and raw != p.read_bytes():raise FileExistsError(f)
  p.write_bytes(raw)
 print(f,'OK')
