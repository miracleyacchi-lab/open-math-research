"""Recreate standard short zip Lean files directly, without transposing a
temporary raw source. This generates data only; always compare to the
specified source hashes and use Lean's ordinary kernel on the result."""
from pathlib import Path
import sys,subprocess as sp
import numpy as np
home=Path(__file__).resolve().parent
tag=sys.argv[1]
assert tag in ('12-89-95','12-120-124','12-139-141')
(a,b,c,n,s,f),A,B,C,*anchors=[list(map(int,l.split()))for l in next(home.glob(tag+'-K*.in')).read_text().splitlines() if l]
q=tag.replace('-','_')
assert A==list(range(a)) and len(anchors)==f and [a,b,c]==list(map(int,tag.split('-')))
r=s+f;d=a+b+c;N=a*b*c
assert s*n+f==(N+d-3)//(d-2)
def pack(v,width):
 if width==16:
  vals=list(v);assert all(0<=e<65536 for e in vals)
  return int.from_bytes(np.array(vals,dtype="<u2").tobytes(),"little")
 ans=0
 for x in reversed(list(v)):assert 0<=x<(1<<width);ans=(ans<<width)+int(x)
 return ans
def inverse(M):
 rows,cols=M.shape
 assert M.min()>=0 and M.max()<5
 raw=sp.run([str(home/'fast_inverse'),str(rows),str(cols)],input=M.astype(np.uint8).tobytes(),stdout=sp.PIPE,check=True).stdout
 U=np.frombuffer(raw,dtype=np.uint8).reshape(cols,rows)
 assert U.max()<5
 for i,row in enumerate(M):
  js=np.flatnonzero(row)
  val=row[js].astype(np.int16)@U[js]
  assert val.max()<=4*4*3*r
  val%=5
  assert val[i]==1 and np.count_nonzero(val)==1
 return U
def words(rows):
 size=(len(rows[0])+1)//2
 z=np.zeros((len(rows),size),dtype=np.uint8)
 z[:,:]=rows[:,::2];z[:,:len(rows[0])//2]+=5*rows[:,1::2]
 return [v[::-1].tobytes().lstrip(b'a').decode()or'a'for v in z+97]
def data(h,seed):
 mask=(1<<64)-1
 def draw():
  nonlocal seed
  seed^=(seed<<13)&mask;seed^=seed>>7;seed^=(seed<<17)&mask
  return 1+seed%4
 pts=[[[draw() for _ in range(m)]for m in(a,b,c)] for _ in range(s)]
 xyz=[pack([v for P in pts for v in P[q]],3) for q in range(3)]
 for row in anchors:
  pts.append([[int(t==idx)for t in range(m)]for idx,m in zip(row,(a,b,c))])
 assert len(pts)==r
 slots={};coords=[]
 for k in range(c):
  for j in range(b):
   i=(h-B[j]-C[k])%n
   if i<a:slots[j+b*k]=len(coords);coords.append((i,j,k))
 width=len(coords)
 M=np.zeros((width,d*r),dtype=np.uint8)
 for row,(i,j,k) in enumerate(coords):
  for t,(x,y,z) in enumerate(pts):
   M[row,t*d+i]=y[j]*z[k]%5
   M[row,t*d+a+j]=x[i]*z[k]%5
   M[row,t*d+a+b+k]=x[i]*y[j]%5
 U=inverse(M)
 data=U.reshape(r,d,width).transpose(1,2,0).reshape(d,width*r)
 trees=[words(data[o:o+m]) for o,m in ((0,a),(a,b),(a+b,c))]
 return xyz,trees,width,pack([slots.get(v,0)for v in range(b*c)],16),pack(slots.keys(),16)
ns='RectangularH3.OrbitFixed28.Five.Packed'
prefix='Zip'+q+'W29'
L='L'+q;R='rev'+q
def name(h):return f'{prefix}B{h}'
def layout():
 assert max(B.count(k)for k in range(n))<=2
 rev=pack([j for k in range(n)for j in [i for i in range(b) if B[i]==k]+[65535]*(2-B.count(k))],16)
 vals=[pack(v,16)for v in [B,C,*zip(*anchors)]]
 return f'''import OrbitZipLookup29
namespace {ns}
def {L} : Layout := ⟨{', '.join(map(hex,vals))}⟩
def {R} : Nat := {hex(rev)}
end {ns}
'''
def block(h,seed):
 reg=f'M{q}h{h}'
 xyz,trees,m,enc,dec=data(h,seed)
 defs=[]
 def split(words,arm,loc=1):
  if len(words)<=10:
   var=f'{reg}{arm}{loc}'
   defs.append(f'private noncomputable def {var} : FastBinary.Tree := fastzip_tree% "'+':'.join(words)+'"')
   return var
  return f'.fork ({split(words[::2],arm,2*loc)}) ({split(words[1::2],arm,2*loc+1)})'
 expr=[split(v,w)for v,w in zip(trees,'uvw')]
 body=f'''import {prefix}Layout
import OrbitFastZip29
import KernelBool
namespace {ns}
set_option exponentiation.threshold 1048576
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000
'''+'\n'.join(defs)+f'''
noncomputable def {reg} : Data :=
  ⟨{', '.join(map(hex,xyz))},
    {', '.join(expr)},
    {m}, {hex(enc)}, {hex(dec)}, fill 7 {r*m}, fill 511 {r*m}⟩
private theorem pre : (covered {R} {L} {b} {n} && validZip {reg} {a} {b} {c} {r}) = true := by kernel_bool_refl
private noncomputable def eachK (k : Nat) := Binary.checkRange (both {R} {L} {reg} {a} {b} {c} {s} {f} {n} {h} k) {a}
'''
 left='  have left0 : Binary.checkRange eachK 0 = true := rfl\n'
 for j in range(0,c,7):
  w=min(7,c-j)
  body+=f'private theorem part{j} : Binary.checkRange (fun i => eachK ({j}+i)) {w} = true := by kernel_bool_refl\n'
  left+=f'  have left{j+w} := extendRows eachK {j} {w} left{j} part{j}\n'
 body+=f'''theorem {reg}_ok : sparse {R} {L} {reg} {a} {b} {c} {s} {f} {n} {h} = true := by
  rw [sparse,Bool.and_eq_true]
  refine ⟨pre,?_⟩
{left}  exact left{c}
#print axioms {reg}_ok
end {ns}
'''
 if tag=="12-89-95":return body
 from zip80gen31 import compact
 return compact(body,r)
def emit(p,text):
 if p.exists():assert p.read_text()==text
 else:
  with p.open('x') as fp:fp.write(text)
 print(p.name,len(text),flush=True)
if __name__=='__main__':
 dest=Path(sys.argv[2]).resolve();dest.mkdir(exist_ok=True)
 lines=(home/('smallchar-5-'+tag+'.log')).read_text().splitlines()
 assert len(lines)==n+1 and lines[-1]==f'Full {n}/{n} GF(5)'
 emit(dest/f'{prefix}Layout.lean',layout())
 hs=[int(x)for x in sys.argv[3:]] if len(sys.argv)>3 else [int(m.split('W29B')[1])for m in (home/'ORDER').read_text().split() if 'W29B'in m]
 for h in hs:
  k,rk,seed,j=lines[h].split();assert int(k)==h and int(j)>0
  emit(dest/(name(h)+'.lean'),block(h,int(seed)))
 if len(sys.argv)==3:sp.run(['sha256sum','-c','--status',str(home/'SOURCE_SHA256')],cwd=dest,check=True)
