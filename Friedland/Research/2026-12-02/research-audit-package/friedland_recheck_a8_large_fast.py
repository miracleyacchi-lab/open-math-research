#!/usr/bin/env python3
"""Independent exact GF2 MSB Gaussian elimination, widths 29..32, 8xmxm."""
import json,time
from pathlib import Path
obj=json.loads(Path('/mnt/data/friedland_eight_8_to_32_gf2_certificates.json').read_text())
for z in obj['records']:
 m=z['m']
 if m<29:continue
 t0=time.monotonic();points=z['factors'];stride=8+2*m;pivots={}
 for k in range(m):
  for j in range(m):
   for i in range(8):
    v=0
    for t,(x,y,zz) in enumerate(points):
     ofs=t*stride
     if (y>>j&1) and (zz>>k&1):v|=1<<(ofs+i)
     if (x>>i&1) and (zz>>k&1):v|=1<<(ofs+8+j)
     if (x>>i&1) and (y>>j&1):v|=1<<(ofs+8+m+k)
    while v:
     kk=v.bit_length()-1
     prev=pivots.get(kk)
     if prev is None:
      pivots[kk]=v
      break
     v^=prev
 rank=len(pivots)
 assert rank==8*m*m==z['rank']
 print('A8_MSB_KJI_VERIFIED',m,rank,'cols',z['cols'],'time',round(time.monotonic()-t0,2),flush=True)
