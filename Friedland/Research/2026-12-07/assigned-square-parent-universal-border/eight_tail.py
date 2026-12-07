"""Replay published 2026-12-01 exact a=8 tail witnesses, independent column orientation."""
from verify3 import rank3,grid_cols
from verify import rank2,tangent_cols
import random
POINTS = [
[0,2,0,2,2,0,0,2,0,2,2,2,2,2],[1,1,2,1,0,0,2,1,0,0,0,2,0,2],[1,0,1,2,2,0,1,0,0,0,0,0,1,1],
[2,0,1,0,1,1,2,0,0,0,0,1,2,2],[0,2,1,2,0,1,0,1,0,0,0,1,2,0],[0,2,2,1,2,0,0,0,0,0,0,2,0,0],
[0,0,1,0,1,1,1,2,0,0,0,1,0,1],[0,1,1,1,2,1,1,2,0,0,0,2,1,0],[1,1,1,2,2,0,0,2,0,0,0,0,2,2],
[0,1,2,2,0,1,0,0,0,0,0,1,1,0],[1,1,0,1,2,1,2,1,0,0,0,2,0,2],[0,2,2,2,2,2,0,1,2,2,0,0,0,0],
[0,0,2,2,0,2,2,0,2,2,0,0,0,0],[0,0,1,1,2,2,0,2,1,1,2,0,0,0],[0,0,2,0,0,1,1,1,0,0,2,0,0,0],
[2,0,2,2,0,1,0,0,1,1,0,0,0,0],[0,1,0,2,0,2,1,2,1,0,0,0,0,0],[1,0,2,1,1,0,1,0,0,0,1,0,0,0],
[0,1,0,1,0,2,0,1,1,2,1,0,0,0],[1,2,2,0,2,0,2,2,2,1,2,0,0,0],[0,0,1,0,0,0,2,1,0,1,2,0,0,0]
]
fac=[(v[:8],v[8:11],v[11:]) for v in POINTS]
rr=rank3(grid_cols(fac,8,3,11,1));assert rr==72
print('EIGHT33_GRID',rr,flush=True)
a,m,r=8,34,125;rng=random.Random(20261129)
xs=rng.sample(range(1,1<<a),r)
pts=[(x,rng.randrange(1,1<<m),rng.randrange(1,1<<m)) for x in xs]
fac=[([i for i in range(a) if x>>i&1],[j for j in range(m) if y>>j&1],[k for k in range(m) if z>>k&1]) for x,y,z in pts]
rr=rank2(tangent_cols(fac,a,m,m));assert rr==9248
print('EIGHT34_SPANS',rr,flush=True)
