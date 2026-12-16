"""Pure recoding, using the existing literal inverses. Validate every
decoded row directly in the given order; no rank search here."""
from pathlib import Path
import re,sys,numpy as np
from zip80gen31 import expanded
prev='Mixed10_154_155W32B'
ns='RectangularH3.OrbitFixed28.Five'
pfx='ZipMix10_154_155W35'
a,b,c,n,s=10,154,155,251,3
def pack(seq):return int.from_bytes(np.array(list(seq),dtype='<u2').tobytes(),'little')
B=[10*j%n for j in range(b)];C=[1540*k%n for k in range(c)]
def layout():
 rev=pack([x for t in range(n)for x in [B.index(t)if t in B else 65535,65535]])
 return f'''import OrbitZipLookup29
namespace {ns}.Packed
def LM35 : Layout := ⟨{hex(pack(B))}, {hex(pack(C))}, 0, 0, 0⟩
def RM35 : Nat := {hex(rev)}
end {ns}.Packed
'''
def words(rows):
 z=np.array(rows[:,::2],copy=True)
 z[:,:rows.shape[1]//2]+=5*rows[:,1::2]
 return [v[::-1].tobytes().lstrip(b'a').decode()or'a'for v in z+97]
def main(src,h,direct=False):
 text=(src/(prev+str(h)+'.lean')).read_text()
 def ex(m):return 'fastzip_tree% "'+':'.join(expanded(t,8) for t in m[1].split(':'))+'"'
 text=re.sub(r'zip80_tree% 8 "([^"]+)"',ex,text).replace('import OrbitRadix80Zip31','import OrbitFastZip29')
 if direct:return text
 old='D10_154_155h'+str(h);new='U35h'+str(h)
 slots=[q//a for q in range(h,a*b*c,n)]
 enc=np.zeros(b*c,dtype=np.uint16);enc[slots]=np.arange(len(slots));m=len(slots)
 assert len(slots)==len(set(slots)) and all(x<b*c for x in slots)
 xyz=re.findall('0x[0-9a-f]+',text.split(' : Data :=\n')[1].splitlines()[0])
 assert len(xyz)==3
 def tree(arm,size):
  mat=np.zeros((s*size,m+1),dtype=np.uint8);seen=set()
  for loc,vals in re.findall('private noncomputable def '+old+arm+r'(\d+) : FastBinary.Tree := fastzip_tree% "([^"]+)"',text):
   bits=bin(int(loc))[3:];stride=2**len(bits);low=int(bits[::-1]or'0',2)
   vs=vals.split(':');assert len(vs)==len(range(low,size*s,stride))
   for idx,word in zip(range(low,size*s,stride),vs):
    assert idx not in seen;seen.add(idx)
    v=np.frombuffer(word.encode(),dtype=np.uint8)[::-1]-97;assert np.all(v<=24)
    mat[idx,:2*len(v):2]=v%5;mat[idx,1:2*len(v):2]=v//5
  assert len(seen)==size*s and not mat[:,m].any()
  return mat[:,:m].reshape(s,size,m).transpose(1,2,0)
 U,V,W=[tree(arm,size)for arm,size in zip('uvw',(a,b,c))]
 x,y,z=[np.array([[(int(w,16)>>3*(t*size+i))%8%5 for t in range(s)]for i in range(size)],dtype=np.int16)for w,size in zip(xyz,[a,b,c])]
 for t,q in enumerate(range(h,a*b*c,n)):
  i,j,k=q%a,q//a%b,q//a//b
  row=U[i]@(y[j]*z[k])+V[j]@(x[i]*z[k])+W[k]@(x[i]*y[j])
  row[t]-=1
  assert not (row%5).any()
 defs=[]
 def split(vals,arm,loc=1):
  if len(vals)<=10:
   var=f'{new}{arm}{loc}'
   defs.append(f'private noncomputable def {var} : FastBinary.Tree := fastzip_tree% "'+':'.join(vals)+'"')
   return var
  return f'.fork ({split(vals[::2],arm,2*loc)}) ({split(vals[1::2],arm,2*loc+1)})'
 expr=[split(words(t.reshape(len(t),m*s)),arm) for t,arm in zip((U,V,W),'uvw')]
 body=f'''import {pfx}Layout
import OrbitFastZip29
import KernelBool
namespace {ns}.Packed
set_option exponentiation.threshold 1048576
set_option maxRecDepth 65536
set_option maxHeartbeats 96000000
'''+'\n'.join(defs)+f'''
noncomputable def {new} : Data :=
  ⟨{', '.join(xyz)},
    {', '.join(expr)},
    {m}, {hex(pack(enc))}, {hex(pack(slots))}, fill 7 {s*m}, fill 511 {s*m}⟩
private theorem pre : (covered RM35 LM35 {b} {n} && validZip {new} {a} {b} {c} {s}) = true := by kernel_bool_refl
private noncomputable def eachK (k : Nat) := Binary.checkRange (both RM35 LM35 {new} {a} {b} {c} {s} 0 {n} {h} k) {a}
'''
 left='  have left0 : Binary.checkRange eachK 0 = true := rfl\n'
 for j in range(0,c,12):
  w=min(12,c-j)
  body+=f'private theorem part{j} : Binary.checkRange (fun i => eachK ({j}+i)) {w} = true := by kernel_bool_refl\n'
  left+=f'  have left{j+w} := extendRows eachK {j} {w} left{j} part{j}\n'
 body+=f'''theorem {new}_ok : sparse RM35 LM35 {new} {a} {b} {c} {s} 0 {n} {h} = true := by
  rw [sparse,Bool.and_eq_true]
  refine ⟨pre,?_⟩
{left}  exact left{c}
#print axioms {new}_ok
end {ns}.Packed
'''
 if 9<=h<=12:
  lines=layout().splitlines()
  body=body.replace('import '+pfx+'Layout','import OrbitZipLookup29')
  body=body.replace('LM35','LM35Local').replace('RM35','RM35Local')
  owned='\n'.join(row.replace('def LM35','private abbrev LM35Local').replace('def RM35','private abbrev RM35Local') for row in lines[2:4])
  body=body.replace('namespace '+ns+'.Packed\n','namespace '+ns+'.Packed\n'+owned+'\n')
 return body
def emit(dst,stem,body):
 p=dst/(stem+'.lean')
 if p.exists():assert p.read_text()==body
 else:
  with p.open('x')as fp:fp.write(body)
 print(stem,len(body),flush=True)
if __name__=='__main__':
 src,dst=map(Path,sys.argv[1:3]);dst.mkdir(exist_ok=True)
 emit(dst,pfx+'Layout',layout())
 for t in sys.argv[3:]:
  h=int(t);assert 8<=h<=124 or h==250
  direct=h==8
  emit(dst,('Mixed10_154_155W35B' if direct else pfx+'B')+t,main(src,h,direct))
