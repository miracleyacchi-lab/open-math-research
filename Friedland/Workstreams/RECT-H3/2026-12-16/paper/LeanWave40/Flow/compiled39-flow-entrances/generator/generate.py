from pathlib import Path
from pivot import collect
from output import produce
import json
def pair(a,j,q0,cycles=8,span=30):
 t=a-2*j
 q0=max(q0,2*(t+5), 4*(4*(j-2)+4))
 data={}
 for q in range(q0,q0+span):
  hit=False
  for seed in range(cycles):
   try:g=collect(j,t,q,seed,attempts=128,verbose=False)
   except (ArithmeticError,AssertionError,IndexError):continue
   if g:
    hit=True
    data[q]=(seed,g)
    break
  if hit and q-1 in data:
   for k in (q-1,q):
    z,g=data[k]
    produce(g)
    print(a,j,k,z,end=' | ',flush=True)
    p=Path(f'seed-A{a}J{j}Q{k}.json')
    s=json.dumps(g,separators=(',',':'),sort_keys=True)
    if p.exists():assert p.read_text()==s
    else:p.write_text(s)
   print(' threshold',q-1+2*j,flush=True)
   return q-1+2*j
 print('No pair found for',a,j,flush=True)
if __name__=='__main__':
 import sys
 a,j,q0=map(int,sys.argv[1:])
 pair(a,j,q0)
