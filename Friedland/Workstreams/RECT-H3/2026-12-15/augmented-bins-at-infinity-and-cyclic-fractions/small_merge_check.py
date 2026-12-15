from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from augmented import layout,plan,spec
from collections import Counter
import numpy as np
rng=np.random.default_rng(5193);co=Counter();tested=[]
for K in range(4,100):
 for d in range(2,K-1):
  M=K+d-1;p=plan(M,K,d)
  if not p:continue
  _,der,merged=p
  if not merged:continue
  k=next(i for i,(b,o) in enumerate(der) if o)
  if len(der[k][0])==max(len(b) for b,o in der):continue
  assert len(der[k][0])==len(der[k-1][0])
  co['gate']+=1
  if len(tested)<24:
   assert spec(M,K,d,rng),(M,K,d)
   tested.append((M,K,d));co['verified']+=1
print('PASS',co,tested,flush=True)
