import argparse, hashlib, json
from pathlib import Path
import numpy as np
ap=argparse.ArgumentParser()
ap.add_argument('input',type=Path);ap.add_argument('output',type=Path)
a=ap.parse_args()
N=1103
def packed(digits):
 return '0x'+format(sum(int(v)<<(10*i) for i,v in enumerate(digits) if v),'x')
manifest=json.loads((a.input/'manifest.json').read_text())
def digest(x):return hashlib.sha256(np.asarray(x,dtype='<u2').tobytes()).hexdigest()
for k in (0,1):
 m=manifest[k]; assert m['bank']==k
 t=np.load(a.input/f'bank{k}.npz')
 for f in ('lower','upper','diagonal','perm'):
  assert digest(t[f])==m[f'{"diag" if f=="diagonal" else f}_sha256_u16le']
 L=np.eye(N,dtype=np.int64);L[np.tril_indices(N,-1)]=t['lower']
 U=np.diag(t['diagonal'].astype(np.int64));U[np.triu_indices(N,1)]=t['upper']
 for kind,rows in [('Lower',L),('Upper',U.T)]:
  name=f'G29Canonical{kind}Tape{k}'
  nums=',\n    '.join(packed(row) for row in rows)
  (a.output/f'{name}.lean').write_text(f'''import Mathlib.Data.Nat.Basic
namespace RectangularH3.External.G29
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
def canonical{kind}TapeArray{k} : Array Nat :=
  #[{nums}]
theorem canonical{kind}TapeSize{k} : canonical{kind}TapeArray{k}.size = 1103 := by rfl
def canonical{kind}Tape{k} (i : Fin 1103) : Nat :=
  canonical{kind}TapeArray{k}[i.val]'(by simpa only [canonical{kind}TapeSize{k}] using i.isLt)
#print axioms canonical{kind}TapeSize{k}
end RectangularH3.External.G29
''')
