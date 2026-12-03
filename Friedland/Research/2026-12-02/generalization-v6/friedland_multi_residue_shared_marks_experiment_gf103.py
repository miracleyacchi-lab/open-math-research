#!/usr/bin/env python3
"""Independent exact finite-field GF(103) audit for selected shared-mark formats."""
import json
from friedland_multi_residue_shared_marks_experiment import check,build
from friedland_square_rank_bminus1_local import rank_mod_numpy

cases=((3,1,2),(4,1,2),(4,1,3),(4,2,2),(5,1,2),(5,1,3),(5,1,4))
for n,t,s in cases:
    outcome=check(n,t,s,p=103,attempts=1)
    assert outcome['shared_full']
    print(json.dumps({'prime':103,**outcome}),flush=True)
mat=build(4,1,2,seed=20261202,shared=True,p=103)
rank=rank_mod_numpy(mat.astype('int32'),103)
assert rank==len(mat)==560
print('INDEPENDENT_NUMPY_GAUSS_JORDAN_REPRODUCED_GF103_5x7x16_RANK560',flush=True)
