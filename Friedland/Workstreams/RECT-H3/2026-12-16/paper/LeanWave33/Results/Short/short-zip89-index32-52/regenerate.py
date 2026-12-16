"""Rebuild literal short-index sources exactly from finite-field seeds.
The optional accelerator has no trusted status: first-pivot order, all
source hashes and the Lean kernel receipts are checked independently."""
from pathlib import Path
import tempfile,sys,os,shutil,subprocess as sp
import numpy as np
import orbit_five28,zip29
home=Path(__file__).resolve().parent
out=Path(sys.argv[1]).resolve();out.mkdir(exist_ok=True)
def faster(M):
  m,n=M.shape
  raw=sp.run([str(home/'fast_inverse'),str(m),str(n)],input=M.astype(np.uint8).tobytes(),stdout=sp.PIPE,check=True).stdout
  U=np.frombuffer(raw,dtype=np.uint8).reshape(n,m)
  assert U.max()<5
  for i,row in enumerate(M):
    js=np.flatnonzero(row)
    prod=(row[js].astype(np.int16)@U[js])%5
    assert prod[i]==1 and np.count_nonzero(prod)==1
  return U
if (home/'fast_inverse').is_file():orbit_five28.inverse=faster
layout=home/'12-89-95-K87-F1.in';seeds=home/'smallchar-5-12-89-95.log'
def emit(n):
  p=Path(n+'.lean')
  q=out/p.name
  if q.exists():assert q.read_bytes()==p.read_bytes()
  else:shutil.copyfile(p,q)
def generate(h):
  with tempfile.TemporaryDirectory() as tmp:
    sub=Path(tmp)
    try:
      os.chdir(sub)
      Path('five-tools/seeds').mkdir(parents=True)
      shutil.copyfile(layout,Path('five-tools/seeds')/layout.name)
      orbit_five28.render(layout,seeds,h,h+1)
      zip29.stage('12-89-95',h,h+1)
      emit('Zip12_89_95W29Layout')
      emit(f'Zip12_89_95W29B{h}')
    finally:os.chdir(home)
if len(sys.argv)>2:
  for h in sys.argv[2:]:generate(int(h))
else:
  for m in (home/'ORDER').read_text().split()[1:]:generate(int(m.split('W29B')[1]))
  sp.run(['sha256sum','-c','--status',str(home/'SOURCE_SHA256')],cwd=out,check=True)
