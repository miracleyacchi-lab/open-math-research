"""Fresh audit, independent of archived search scripts. GF(3) packed two masks."""
import json,time
from pathlib import Path
j=json.loads(Path('/mnt/data/friedland_7_9_26_47_complete_certificates.json').read_text())
assert j['prime']==3 and [s['c'] for s in j['records']]==list(range(26,48))

def add(a1,a2,b1,b2):
 a0=~(a1|a2);b0=~(b1|b2)
 o=(a1&b0)|(a0&b1)|(a2&b2)
 t=(a2&b0)|(a0&b2)|(a1&b1)
 return o,t

def audit(item):
 c=item['c'];pts=item['factors'];r=len(pts);s=16+c;basis={};start=time.monotonic()
 X=[tuple(x//3**i%3 for i in range(7)) for x,y,z in pts]
 Y=[tuple(y//3**i%3 for i in range(9)) for x,y,z in pts]
 Z=[tuple(z//3**i%3 for i in range(c)) for x,y,z in pts]
 for k in range(c):
  for j in range(9):
   for i in range(7):
    ones=twos=0
    for t in range(r):
     off=t*s
     for pos,v in ((off+i,Y[t][j]*Z[t][k]%3),(off+7+j,X[t][i]*Z[t][k]%3),(off+16+k,X[t][i]*Y[t][j]%3)):
      if v==1:ones|=1<<pos
      elif v==2:twos|=1<<pos
    while ones|twos:
     v=(ones|twos).bit_length()-1
     if v not in basis:
      if twos>>v&1:ones,twos=twos,ones
      basis[v]=(ones,twos)
      break
     v1,v2=basis[v]
     ones,twos=add(ones,twos,v2,v1) if ones>>v&1 else add(ones,twos,v1,v2)
 rank=len(basis)
 assert rank==63*c==item['rank_msb']==item['rows'],(c,rank)
 assert r==(63*c+c+13)//(c+14)
 return (c,r,63*c,rank,round(time.monotonic()-start,2))
for s in j['records']:
 print('VERIFIED',*audit(s),flush=True)
print('ALL_22_INDEPENDENT_GF3_SUCCESS',flush=True)
