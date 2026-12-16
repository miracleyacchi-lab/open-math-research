from pathlib import Path
from collections import defaultdict,Counter
import sys
ns='RectangularH3.Packet.SplitPerm'
def ints(f):return [list(map(int,x.split())) for x in Path(f).read_text().splitlines()]
def pack(xs):return sum(x*64**i for i,x in enumerate(xs))
def inv(xs):return [xs.index(i) for i in range(len(xs))]
def tofull(x):
 a,b,c,tr,f,q,s,w,*plan=x
 A=a if tr==0 else b
 R=(a*b*c+a+b+c-3)//(a+b+c-2)
 assert len(plan)==A
 vals=[[((i+1)*R)//A-i*R//A,(i+f)%A,(i+q)%A,(i+s)%A,(i+s-w)%A,y%64,y//64%64,y//4096] for i,y in enumerate(plan)]
 return [a,b,c,tr]+sum(vals,[])
def encode(arr):
 a,b,c,tr,*r=arr
 x,y=(a,b)if not tr else (b,a)
 assert len(r)==8*x
 M,F,Q,S,X,T,H,N=[r[i::8] for i in range(8)]
 assert all(len(set(v))==x for v in [F,Q,S,X])
 assert all(0<=n<64 for n in r)
 assert sum(M)==(a*b*c+a+b+c-3)//(a+b+c-2)
 words=[M,F,inv(F),Q,inv(Q),S,inv(S),X,inv(X)]
 z=sum(pack(v)*64**(i*x) for i,v in enumerate(words))
 code=sum((t+h*64+n*4096)*262144**i for i,(t,h,n) in enumerate(zip(T,H,N)))
 return a+32*b+4096*c+1048576*(tr+2*(z+code*64**(9*x)))
def emit(k,files,prior):
 A={tuple(r) for r in ints('unresolved17D')}
 out={}
 for file in files:
  for row in ints(file):
   tri=tuple(row[:3])
   if row[3]==-1 or tri in out or tri in prior:continue
   assert tri in A
   if file.startswith('wave'):row=tofull(row)
   out[tri]=encode(row)
 vals=list(out.values())
 s=['import MidSplitPermTest','',f'namespace {ns}','','set_option maxRecDepth 4200','set_option maxHeartbeats 4800000','']
 s.extend([f'def data{k} : List Nat := [',',\n'.join(f'  {z}' for z in vals)+']',''])
 s.extend([f'theorem verified{k} : data{k}.all packedOK = true := by decide +kernel',f'#print axioms verified{k}',f'end {ns}'])
 Path(f'MidSplitPermData{k}.lean').write_text('\n'.join(s)+'\n')
 print('dataset',k,'keys',len(vals))
 return set(out.keys())
if __name__=='__main__':
 selected=set()
 for i,files in enumerate(sys.argv[1:]):
  selected|=emit(i,files.split(','),selected)
 print('distinct',len(selected))
 miss={tuple(row) for row in ints('unresolved17D')}-selected
 print('outside',len(miss),'covered',26430-len(miss))
 print('PACKETS31 outside',sorted(miss & {tuple(r) for r in ints('pack31.in')}))
 Path('unresolved18A').write_text(''.join(' '.join(map(str,t))+'\n' for t in sorted(miss)))
