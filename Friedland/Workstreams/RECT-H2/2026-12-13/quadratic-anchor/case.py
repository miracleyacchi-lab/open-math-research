from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/"SQUARE-H2/2026-12-13/binary-anchors"))
from anchors import dimensions,cols
import random
def make4(a,b,c,t):
 rng=random.Random(t)
 dirs=[]
 for x in range(8):
  for y in range(8):
   if x&y or not x:continue
   dirs.append((x,y))
 assert len(dirs)==19
 rng.shuffle(dirs)
 n,r=dimensions(a,b,c)
 d=dirs*(r//19+1)
 def nz(m):
  v=[rng.randrange(3) for _ in range(m)]
  return tuple(sum((x==k)<<i for i,x in enumerate(v)) for k in [1,2])
 p=[]
 for i in range(r):
  y1,y2=nz(b);z1,z2=nz(c)
  p.append(((d[i][0],y1,z1),(d[i][1],y2,z2)))
 return p

def trial(a,b,c,t):
 n,r=dimensions(a,b,c)
 p=make4(a,b,c,t)
 U=[u for u,v in p];V=[v for u,v in p];W=[tuple(x^y for x,y in zip(u,v)) for u,v in p]
 piv={};ops=[]
 for u,v,w in zip(*(cols(a,b,c,l) for l in [U,V,W])):
  x=(u^v)|((u^w)<<n)
  for i,z in piv.items():
   if x>>i&1:x^=z
  if not x:ops.extend([4095,4095]);continue
  j=x.bit_length()-1;piv[j]=x;ops.append(j)
  x=(u^w)|((v^w)<<n)
  for i,z in piv.items():
   if x>>i&1:x^=z
  assert x
  j=x.bit_length()-1;piv[j]=x;ops.append(j)
  if len(piv)==2*n:break
 return len(piv)//2,ops,p


rk,o,p=trial(3,12,20,30)
assert rk==720
u,v=zip(*p)
z=[tuple(a|b for a,b in zip(x,y)) for x,y in p]
ops=sum(j<<(12*i) for i,j in enumerate(o))
Path('CaseFour.lean').write_text(f'''import Four
namespace Friedland.Binary.Four
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def factors : Table := ⟨#{list(u)},#{list(v)},#{z}⟩
def ops : ℕ := {hex(ops)}
theorem pass : check 3 12 20 22 factors {len(o)} ops=true := by decide +kernel
end Friedland.Binary.Four
''')
print(len(o))
