"""Stage only 387 allocation groups that have no accepted aggregate pin."""
import hashlib,json,re,shutil
from pathlib import Path
r=Path.cwd()
prev=r/'h3-dispatch-1419'/'inbox'
q=r/'h3-dispatch-1444'/'inbox'
s=r/'h3-root-1328'/'reconstructed'
old=json.loads(next(prev.glob('*A19B1Residual0*')).read_text())
ref=':'.join(old['lean_path'].split(':')[1:])
for j,g in enumerate(('A25B0','A21B0','A22B0','A22B1','A22B2','A23B0','A24B0')):
 m='ThirdAlloc'+g
 t=r/'h3-root-1444'/g
 t.mkdir(parents=True,exist_ok=True)
 for p in sorted(s.glob(m+'*.lean')):
  n=p.stem
  k=n.removeprefix('ThirdAlloc')
  data=p.read_text()
  leaves=re.findall(r'^import ('+m+r'Residual\d+)$',data,re.M)
  sha=hashlib.sha256(p.read_bytes()).hexdigest()
  fn=t/p.name
  if fn.is_file():
   assert fn.read_bytes()==p.read_bytes()
  else:
   shutil.copyfile(p,fn)
  decl=f"RectangularH3.EarlyTransport46.allocations{k}_{'receipt' if n==m else 'checked'}"
  assert f'theorem {decl.split(".")[-1]}' in data
  (t/f'{n}.audit-decls').write_text(decl+'\n')
  d={'lane':'early','module':n,'stage':str(t),'lean_path':str(t)+':'+ref,'deps':leaves,'source_sha256':sha,'priority':-175+j*3-(1 if n==m else 0)}
  z=q/f'early-{n}-historical-1444.json'
  tmp=z.with_suffix('.tmp')
  tmp.write_text(json.dumps(d)+'\n')
  tmp.replace(z)
