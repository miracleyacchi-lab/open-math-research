"""Regenerate Lean data only; neither slice scope nor proof logic is modified."""
from pathlib import Path
import json
from generate import write_one,data
import hashlib
def ternary_render(a,b,c,pts):
 from replay_ternary import chunks
 values=chunks(a,b,c,pts)
 pairs=zip(values[::2],values[1::2])
 f=f'T{a}_{b}_{c}'
 s='import PackedGF3\nnamespace RectangularH3.Ternary\n'+f'def {f} : Data :=\n  ⟨'+',\n   '.join('('+hex(m)+','+hex(n)+')' for m,n in pairs)+'⟩\n\n'
 if a==4 and b==9 and c>=17:s+='set_option maxRecDepth 8192 in\n'
 s+='set_option exponentiation.threshold 8192 in\nset_option maxHeartbeats 30000000 in\n'
 s+=f'theorem {f}_verified : check {f} {a} {b} {c} {len(pts)} = true := by rfl\n#print axioms {f}_verified\nend RectangularH3.Ternary\n'
 return s
def main():
 root=Path(__file__).resolve().parent
 assert Path.cwd()==root, 'Run in this directory'
 sha=root/'SHA256SUMS'
 manifest={}
 if sha.exists():
  manifest={n:h for line in sha.read_text().splitlines() for h,n in [line.split('  ')]}
 for f in sorted(root.glob('wit-*.json')):
  a,b,c=map(int,f.stem.split('-')[1:])
  target=Path(f'GF2Data{a}_{b}_{c}.lean')
  fast=Path(f'FastGF2Data{a}_{b}_{c}.lean')
  if target.name in manifest and not target.exists():write_one(a,b,c,json.loads(f.read_text()))
  if fast.name in manifest and not fast.exists():
   from fast_render import generate
   generate(a,b,c)
  if fast.name in manifest:assert hashlib.sha256(fast.read_bytes()).hexdigest()==manifest[fast.name]
  if target.name in manifest:assert hashlib.sha256(target.read_bytes()).hexdigest()==manifest[target.name]
 for f in sorted(root.glob('tern-*.json')):
  a,b,c=map(int,f.stem.split('-')[1:])
  target=Path(f'GF3Data{a}_{b}_{c}.lean')
  if not target.exists():
   pts=json.loads(f.read_text())
   with target.open('x') as stream:stream.write(ternary_render(a,b,c,pts))
  if target.name in manifest:assert hashlib.sha256(target.read_bytes()).hexdigest()==manifest[target.name]
 print('PASS verified SHA256 of materialized witnesses')
if __name__=='__main__':main()
