#!/usr/bin/env python3
"""Exact GF(11) 32x32 Cross(8,2,8) rank certificate, pure stdlib."""
import json
from pathlib import Path
D=json.loads(Path(__file__).with_name('cross8_2_8_gf11.json').read_text())
p=D['prime'];a=D['a'];h=D['h'];extra=D['extra']
assert (p,a,h,extra)==(11,8,2,8)
rows=[]
for i in range(a):
 for j in range(h):
  for k in range(h):
   row=[]
   for t in range(extra):
    row.extend([(D['X2'][t][i]*D['Z'][t][k] if q==j else 0)%p for q in range(h)])
    row.extend([(D['X1'][t][i]*D['Y'][t][j] if q==k else 0)%p for q in range(h)])
   rows.append(row)
r=0;cols=len(rows[0])
for col in range(cols):
 if r==len(rows):break
 pivot=next((q for q in range(r,len(rows)) if rows[q][col]),None)
 if pivot is None:continue
 rows[r],rows[pivot]=rows[pivot],rows[r]
 v=pow(rows[r][col],-1,p)
 for j in range(col,cols):rows[r][j]=rows[r][j]*v%p
 for q in range(r+1,len(rows)):
  d=rows[q][col]
  if d:
   for j in range(col,cols):rows[q][j]=(rows[q][j]-d*rows[r][j])%p
 r+=1
assert r==len(rows)==32==D['rank']
print('CROSS_8_2_8_GF11_EXACT_32x32_FULL_RANK')
