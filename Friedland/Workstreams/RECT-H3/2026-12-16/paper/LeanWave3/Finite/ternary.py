import numpy as np
from pathlib import Path
import sys,json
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
  factors=B[:,j].copy(); factors[i]=0
  B=(B-factors[:,None]*B[i])%3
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
def theorem(a,b,c,pts,C):
 n=a*b*c;m=a+b+c;r=len(pts)
 info=[]
 for h in range(3):info.append(encode([p[h] for p in pts]))
 for j0,j1 in zip([0,a,a+b],[a,a+b,m]):info.append(encode(C.reshape(r,m,n)[:,j0:j1,:]))
 f=f'T{a}_{b}_{c}'
 s='import PackedGF3\nnamespace RectangularH3.Ternary\n'+f'def {f} : Data :=\n  ⟨'+',\n   '.join('('+hex(m)+','+hex(n)+')' for m,n in info)+'⟩\n\n'
 s+='set_option exponentiation.threshold 8192 in\nset_option maxHeartbeats 30000000 in\n'
 s+=f'theorem {f}_verified : check {f} {a} {b} {c} {r} = true := by rfl\n#print axioms {f}_verified\nend RectangularH3.Ternary\n'
 Path(f'GF3Data{a}_{b}_{c}.lean').write_text(s)
def main(a,b,c):
 n=a*b*c;r=(n+a+b+c-3)//(a+b+c-2)
 f=Path(f'tern-{a}-{b}-{c}.json')
 rng=np.random.default_rng(n)
 for i in range(200):
  pts=json.loads(f.read_text()) if f.exists() else [[rng.integers(0,3,w).tolist() for w in (a,b,c)] for t in range(r)]
  C=inv(dense(a,b,c,pts))
  if C is not None:
   f.write_text(json.dumps(pts));theorem(a,b,c,pts,C)
   print(a,b,c,'PASS',i,flush=True);return
 raise ValueError((a,b,c))
if __name__=='__main__':main(*map(int,sys.argv[1:]))
