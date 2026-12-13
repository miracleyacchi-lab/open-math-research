"""From the directory containing Cards.lean, regenerate the three Lean proof modules.
The integer row combinations are hints. Each output theorem checks them in the kernel.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'even-and-geometry'))
import independent as ind
import numpy as np
ind.verify=lambda a,label: a
def choose(A,P):
 n=len(A);R=[{j:int(v)%P for j,v in enumerate(row) if v%P} for row in A.T]
 prev=[[] for _ in R];plan=[]
 for it in range(n):
  cnt=[0]*n
  for r in R:
   for j in r:cnt[j]+=1
  try:_,_,i,j=min(((len(r)-1)*(cnt[j]-1),len(r),i,j) for i,r in enumerate(R) for j in r)
  except ValueError:return []
  row=R[i];inv=pow(row[j],-1,P)
  plan.append((i,j,prev[i]))
  R[i]={}
  for k,r in enumerate(R):
   if j not in r:continue
   c=(-inv*r[j])%P
   prev[k].append((it,c))
   for l,v in row.items():
    q=(r.get(l,0)+c*v)%P
    if q:r[l]=q
    else:r.pop(l,None)
 return plan

def plan(i):
 A=ind.jet(i);steps=choose(A,8191)
 assert len(steps)==len(A)
 rows=[]
 for k,(a,j,prev) in enumerate(steps):
  w=sum(((k-1-u)*8192+c)<<(22*t) for t,(u,c) in enumerate(prev))
  rows.append(f'⟨{a},{j},{len(prev)},0x{w:x}⟩')
 return A,'[\n  '+',\n  '.join(rows)+']'
def gen(i):
 A,p=plan(i)
 return f'''
def steps{i} : List Step := {p}
theorem checked{i} : run {len(A)} (encoded data{i} sel{i}) steps{i} [] 0=true := by decide +kernel
'''
def bundle(path,ids,src='Bridge'):
 Path(path+'.lean').write_text(f'''import {src}
namespace ResearchVerification.Friedland.SquareH2.RestrictedDirectJet
open _root_.Friedland.Word
set_option maxRecDepth 100000
set_option maxHeartbeats 0
'''+''.join(gen(i) for i in ids)+'''
end ResearchVerification.Friedland.SquareH2.RestrictedDirectJet
''')

if __name__=='__main__':
 if not __debug__: raise RuntimeError('Assertions required')
 bundle('PackA',[5,2,9,6])
 bundle('PackB',[3,10,7])
 bundle('PackC',[11])
