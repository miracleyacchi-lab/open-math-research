#!/usr/bin/env python3
import json,numpy as np
from verify_five_factor_equal_axes_seed import p,jac,getminor
rg=np.random.default_rng(298877)
def points(dims,s):return [[[1]+rg.integers(1,p,d-1).tolist() for d in dims] for j in range(s)]
P=points([2,2,2,2,3],7); Q=jac([2,2,2,2,3],P)
C={"delta1":{"points":P,"lower":getminor(Q[:,:42],42),"upper":getminor(Q,48)}}
P=points([2,2,2,2,4],8); Q=jac([2,2,2,2,4],P)
C["delta2"]={"points":P,"perfect":getminor(Q,64)}
print(json.dumps(C,separators=(",",":")))
