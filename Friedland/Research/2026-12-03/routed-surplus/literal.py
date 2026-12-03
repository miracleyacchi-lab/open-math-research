import numpy as np
from verify import global_test,fast_rank
from base import rank
for p in (1009,1013):
    rng=np.random.default_rng(2026120312+p)
    for m,n in [(6,8),(12,7),(23,23),(31,25)]:
        A=rng.integers(0,p,(m,n),dtype=np.int64);assert fast_rank(A,p)==rank(A,p)
    for attempt in range(1,7):
        try:
            global_test(7,13,p,rng,True)
            print('ACCEPTED',p,'attempt',attempt,flush=True);break
        except AssertionError as e:
            print('REJECTED SAMPLE',p,'attempt',attempt,repr(e),flush=True)
    else:raise AssertionError('No witness')
print('LITERAL_DIRECT_VERIFIED 2',flush=True)
