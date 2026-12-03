#!/usr/bin/env python3
"""Second elimination implementation for previously recovered finite border witnesses.
All matrix entries are reconstructed from the exact original Border definition.
"""
import json
import numpy as np
from certify_seven_even_10_28 import border_matrix
from certify_seven_85_border_gf11 import trial, actual_matrix
from check_tangent import rank_mod_numba
p=11
for m in (10,28):
  A=border_matrix(m).astype(np.int64)
  rank=int(rank_mod_numba(np.ascontiguousarray(A.T),p))
  print(json.dumps({'m':m,'rows':A.shape[0],'columns':A.shape[1],'rank':rank,'method':'transposed_Numba_elimination','prime':p,'full':rank==A.shape[0]},sort_keys=True),flush=True)
  assert rank==A.shape[0]
res,data=trial(20261129)
A=actual_matrix(data).astype(np.int64)
rank=int(rank_mod_numba(np.ascontiguousarray(A.T),p))
print(json.dumps({'m':85,'rows':A.shape[0],'columns':A.shape[1],'rank':rank,'method':'transposed_Numba_elimination','prime':p,'full':rank==A.shape[0]},sort_keys=True),flush=True)
assert rank==A.shape[0]
print('THREE_BORDERS_INDEPENDENT_TRANSPOSE_RANK_VERIFIED')
