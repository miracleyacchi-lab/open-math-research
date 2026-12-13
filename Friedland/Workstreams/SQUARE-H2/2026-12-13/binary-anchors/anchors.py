import random
def dimensions(a,b,c):
 n=a*b*c
 return n,(n+a+b+c-3)//(a+b+c-2)
def make(a,b,c,seed):
 n,r=dimensions(a,b,c)
 rng=random.Random(seed)
 pts=[tuple(rng.randrange(1,1<<k) for k in [a,b,c]) for _ in range(r)]
 return pts
def wide(k,stride,x):
 return sum(((x>>i)&1)<<(stride*i) for i in range(k))
def cols(a,b,c,p):
 for x,y,z in p:
  X=wide(a,b*c,x);Y=wide(b,c,y)
  for i in range(a):yield (Y*z)<<(b*c*i)
  for j in range(b):yield (X*z)<<(c*j)
  for k in range(c):yield (X*Y)<<k
def rank(a,b,c,p):
 piv={};ids=[]
 for i,x in enumerate(cols(a,b,c,p)):
  while x:
   k=x.bit_length()-1
   if k in piv:x^=piv[k]
   else:piv[k]=x;ids.append(i);break
 return ids

from pathlib import Path
def op(a,b,c,t):
 n,r=dimensions(a,b,c)
 p=make(a,b,c,t)
 orig=list(cols(a,b,c,p));piv={};path=[]
 for x in orig:
  for i,v in piv.items():
   if (x>>i)&1:x ^= v
  if x:
   k=x.bit_length()-1
   piv[k]=x;path.append(k)
  else:path.append(4095)
  if len(piv)==n:break
 assert len(piv)==n
 op=sum(v<<(12*i) for i,v in enumerate(path))
 A=sum(v<<(n*i) for i,v in enumerate(orig))
 assert len(orig)==(a+b+c)*r
 return n,len(orig),len(path),A,op,p

def chk(a,b,c,t,prefix='CheckBin'):
 n,M,m,A,ops,p=op(a,b,c,t)
 r=len(p)
 pp=','.join(f'({x},{y},{z})' for x,y,z in p)
 Path(f'{prefix}{n}.lean').write_text(f'''import BitData
namespace Friedland.Binary.Ex{n}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def P : Array Point := #[{pp}]
def ops : ℕ := {hex(ops)}
theorem check : verify {a} {b} {c} {r} P {m} ops=true := by decide +kernel
end Friedland.Binary.Ex{n}
''')

def improve(p):
 p=Path(p)
 s=p.read_text().replace('import BitData','import BitGroup')
 s=s.replace(':= by decide +kernel',':= by\n  rw [← of_fast]\n  decide +kernel')
 p.write_text(s)

if __name__=='__main__':
 for a,b,t in [(8,9,39),(8,10,1),(9,9,0),(9,10,0),(9,11,0),(10,10,0),(11,11,7),(9,12,1),(11,12,10),(12,12,0),(8,15,29),(9,15,0),(8,16,24)]:
  chk(a,b,b,t)
  if a*b*b >=1584:improve(f'CheckBin{a*b*b}.lean')
