"""Deterministic untrusted mixed-radix Lean data for 10 by 154 by 155.
Use python3 generate.py DIR FIRST LIMIT where the last two are positions
in the order 0,1,...,124,250 (LIMIT is exclusive). No Lean assertions
are imported from this numerical generation step.
"""
import sys,os,subprocess as sp
from pathlib import Path
import numpy as np
from zip80gen31 import compact
home=Path(__file__).resolve().parent
a,b,c,s,n=10,154,155,3,251
q=f'{a}_{b}_{c}';N=a*b*c;d=a+b+c
assert s*n==(N+d-3)//(d-2)
K=[h for h in range(n) if h <= (N-1-h)%n]
assert K==list(range(125))+[250]
def pack(v,width):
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
  assert val.max()<=4*4*3*s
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
 M=np.zeros((len(range(h,N,n)),d*s),dtype=np.uint8)
 for row,v in enumerate(range(h,N,n)):
  i,j,k=v%a,v//a%b,v//a//b
  for t,(x,y,z) in enumerate(pts):
   M[row,t*d+i]=y[j]*z[k]%5
   M[row,t*d+a+j]=x[i]*z[k]%5
   M[row,t*d+a+b+k]=x[i]*y[j]%5
 U=inverse(M)
 trees=[words(U[[t*d+off+v for t in range(s) for v in range(m)]]) for off,m in [(0,a),(a,b),(a+b,c)]]
 return xyz,trees,len(M)
ns='RectangularH3.OrbitFixed28.Five.Radix29'
def name(h):return f'Mixed{q}W32B{h}'
def block(h,seed):
 reg=f'D{q}h{h}'
 xyz,trees,m=data(h,seed)
 defs=[]
 def split(words,arm,loc=1):
  if len(words)<=36:
   var=f'{reg}{arm}{loc}'
   defs.append(f'private noncomputable def {var} : FastBinary.Tree := fastzip_tree% "'+':'.join(words)+'"')
   return var
  return f'.fork ({split(words[::2],arm,2*loc)}) ({split(words[1::2],arm,2*loc+1)})'
 expr=[split(v,w)for v,w in zip(trees,'uvw')]
 body=f'''import OrbitFiveRadix29
import OrbitFastZip29
import KernelBool
namespace {ns}
set_option exponentiation.threshold 65536
set_option maxRecDepth 32768
set_option maxHeartbeats 96000000
'''+'\n'.join(defs)+f'''
noncomputable def {reg} : Data :=
  ⟨{', '.join(map(hex,xyz))},
    {', '.join(expr)},
    {m}, 0, 0, {hex(pack([7]*m,12))}, {hex(pack([511]*m,12))}⟩
private theorem validData : valid {reg} {a} {b} {c} {s} = true := by kernel_bool_refl
'''
 t=f'checkRow {reg} {a} {b} {c} {s} {n} {h}'
 left=f'  have left0 : Binary.checkRange ({t}) 0 = true := rfl\n'
 end=N//n+1
 for j in range(0,end,200):
  w=min(200,end-j)
  body+=f'private theorem part{j} : Binary.checkRange (fun i => {t} ({j}+i)) {w} = true := by kernel_bool_refl\n'
  left+=f'  have left{j+w} := extendRows ({t}) {j} {w} left{j} part{j}\n'
 body+=f'''theorem {reg}_ok : test {reg} {a} {b} {c} {s} {n} {h} = true := by
  rw [test,Bool.and_eq_true]
  refine ⟨validData,?_⟩
{left}  exact left{end}
#print axioms {reg}_ok
end {ns}
'''
 return compact(body,8)
def terminal():
 body=''.join(f'import {name(h)}\n'for h in K)+f'''import OrbitFiveRadixSound29
import Mathlib.Tactic.FinCases

namespace {ns}
set_option maxHeartbeats 48000000
set_option maxRecDepth 8192
/-- Mixed-radix reflection h ↦ (abc-1-h) mod 251 fixes only 250. -/
theorem radix_grid_{q} : GridSpan {a} {b} {c} {s*n} := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  apply grid_of_independent_blocks (s:={s}) (p:=5) (weightA {a} {n}) (weightB {a} {b} {n}) (weightC {a} {b} {c} {n})
  intro h
  fin_cases h
'''
 for h in range(n):
  i=min(h,(N-1-h)%n);assert i in K
  body+=f'  · exact has_block (a:={a}) (b:={b}) (c:={c}) (s:={s}) (n:={n}) (h:={h}) (e:={str(i<h).lower()}) (by decide) D{q}h{i}_ok\n'
 return body+f'#print axioms radix_grid_{q}\nend {ns}\n'
def emit(p,text):
 if p.exists():assert p.read_text()==text
 else:
  with p.open('x') as fp:fp.write(text)
 print(p.name,len(text),flush=True)
if __name__=='__main__':
 dest=Path(sys.argv[1]);dest.mkdir(exist_ok=True)
 first,end=map(int,sys.argv[2:]);assert 0<=first<end<=len(K)
 lines=(home/'seed320.log').read_text().splitlines()
 for h in K[first:end]:
  k,r,seed,j=lines[h].split();assert int(k)==h and int(j)>0 and r in ('951/951','950/950')
  emit(dest/(name(h)+'.lean'),block(h,int(seed)))
 emit(dest/f'Mixed{q}W32Grid.lean',terminal())
 emit(dest/'mixed32.order',''.join(name(h)+'\n'for h in K))
