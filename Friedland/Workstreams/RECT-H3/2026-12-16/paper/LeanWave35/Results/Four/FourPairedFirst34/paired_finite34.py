"""Construct full GF(3) tangent right inverses on the first genuine positive deficits."""
import itertools, json, random, sys
from pathlib import Path
import numpy as np

def dense(a,b,c,pts):
 n=a*b*c; m=a+b+c
 A=np.zeros((n,len(pts)*m),dtype=np.int16)
 for t,(x,y,z) in enumerate(pts):
  A[:,t*m:t*m+a]=(np.eye(a,dtype=np.int16)[:,None,None,:]*np.einsum('j,k->jk',y,z)[None,:,:,None]).reshape(n,a)
  A[:,t*m+a:t*m+a+b]=(np.eye(b,dtype=np.int16)[None,:,None,:]*np.einsum('i,k->ik',x,z)[:,None,:,None]).reshape(n,b)
  A[:,t*m+a+b:t*m+m]=(np.eye(c,dtype=np.int16)[None,None,:,:]*np.einsum('i,j->ij',x,y)[:,:,None,None]).reshape(n,c)
 return A%3

def inv(A):
 n,m=A.shape
 B=np.hstack((A,np.eye(n,dtype=np.int16)))
 piv=[]
 i=0
 for j in range(m):
  candidates=np.flatnonzero(B[i:,j])
  if not len(candidates):continue
  v=i+candidates[0]
  B[[i,v]]=B[[v,i]]
  B[i]=(B[i]*B[i,j])%3
  f=B[:,j].copy(); f[i]=0
  B=(B-f[:,None]*B[i])%3
  piv.append(j)
  i+=1
  if i==n:
   C=np.zeros((m,n),dtype=np.int16)
   C[piv]=B[:,m:]
   assert np.array_equal((A@C)%3,np.eye(n))
   return C

def encode(v):
 v=np.asarray(v).ravel()
 return tuple(int.from_bytes(np.packbits(v==k,bitorder='little').tobytes(),'little') for k in (1,2))

def make(b,c):
 a=4;n=a*b*c;m=a+b+c
 r=(n+m-3)//(m-2)
 assert 4<=b<c<3*(b-1) and r%2==1 and (2*b-r//2-1)*(c-r//2-1)>(r//2)*(r//2-b+2)
 assert 4*(m*r)<32768
 xs=[t for t in itertools.product(range(3),repeat=4) if next((x for x in t if x),0)==1]
 rand=random.Random(34017+111*b)
 name=f'Paired4_{b}_{c}'
 out=Path(name+'.json')
 if out.exists():
  pts=json.loads(out.read_text()); C=inv(dense(a,b,c,pts));assert C is not None
 else:
  for k in range(64):
   pts=[(x,[rand.randrange(3) for _ in range(b)],[rand.randrange(3) for _ in range(c)]) for x in rand.sample(xs,r)]
   C=inv(dense(a,b,c,pts))
   if C is not None: print(f'Full GF(3) tangent inverse {a},{b},{c} trial {k}',flush=True);break
  else: raise ValueError(b)
  out.write_text(json.dumps(pts)+'\n')
 ns=f'RectangularH3.Ternary.{name}'
 info=[encode([p[z] for p in pts]) for z in range(3)]
 info.extend(encode(C.reshape(r,m,n)[:,i:j,:]) for i,j in zip((0,a,a+b),(a,a+b,m)))
 Path(f'{name}Data.lean').write_text(f'import PackedGF3\nnamespace {ns}\ndef D : Data :=\n  ⟨'+',\n   '.join('('+hex(x)+','+hex(y)+')' for x,y in info)+f'⟩\nend {ns}\n')
 paths=[name+'Data']
 for i in range(a):
  part=f'{name}Plane{i}';paths.append(part)
  Path(part+'.lean').write_text(f'''import {name}Data
namespace {ns}
open Binary (slot checkRange)
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192

theorem plane{i} : checkRange (fun j => checkRange (fun k =>
    accum (block D 4 {b} {c} {i} j k) {r} == (2^(slot {b} {c} {i} j k), 0)) {c}) {b} = true := by
  rfl

#print axioms plane{i}
end {ns}
''')
 mod=name+'Grid';paths.append(mod)
 Path(mod+'.lean').write_text('import Mathlib.Tactic.FinCases\nimport TernaryTangent\nimport TernaryParts\n'+''.join('import '+p+'\n' for p in paths[1:-1])+f'''
namespace {ns}

theorem witnessCheck : check D 4 {b} {c} {r} = true := by
  unfold check
  apply checked_of_each
  intro i
  fin_cases i
'''+''.join(f'  · exact plane{i}\n' for i in range(a))+f'''
theorem exact_grid : GridSpan 4 {b} {c} (expected 4 {b} {c}) :=
  ternary_grid (by decide) witnessCheck

#print axioms witnessCheck
#print axioms exact_grid
end {ns}
''')
 Path(name+'.modules').write_text('\n'.join(paths)+'\n')
 print(name,'PASS',r,n,m*r,np.__version__,flush=True)

if __name__=='__main__':make(*map(int,sys.argv[1:]))
