import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import augmented as A
import module_check as H
from collections import Counter
import numpy as np
rng=np.random.default_rng(5182);co=Counter()
# stress module construction separately (no expensive generic finite root rank).
for i in range(600):
 M=int(rng.integers(4,35));K=int(rng.integers(3,M));d=int(rng.integers(1,K-1))
 a=H.check(M,K,d,rng)
 if a is not None:co['module']+=1
# exact actual augmented rows, including maximal block merge
for M in range(5,21):
 for K in range(3,M):
  for d in range(1,K-1):
   x=A.plan(M,K,d)
   if x is None or not x[2]:continue
   assert A.spec(M,K,d,rng),(M,K,d)
   co['merged actual']+=1
print('PASS',co,flush=True)
