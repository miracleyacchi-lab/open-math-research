"""Generate only the two local null witnesses for G29 Block01 (not a Lean proof)."""
import argparse, hashlib, importlib.util, json, sys, time
from pathlib import Path
import numpy as np

ap = argparse.ArgumentParser()
ap.add_argument('evidence', type=Path)
ap.add_argument('--output', type=Path)
opt = ap.parse_args()
spec = importlib.util.spec_from_file_location('g29', opt.evidence/'g29_25_47_75.py')
g = importlib.util.module_from_spec(spec)
spec.loader.exec_module(g)
j = json.loads((opt.evidence/'g29_25_47_75_light.json').read_text())
b = j['blocks']['0,1']
r = g.rows((0,1))
X,Y = g.values(1)
A,pivots = g.mat(r,(0,1),X,Y)
p = 1009
assert A.shape == (2210,2208)
s = set(b['cols'])
assert len(b['cols']) == len(s) == 2208 and s == set(range(2210)) - {0,609}
assert r[1216:1218] == [(120,121,(0,1)),(121,120,(0,1))]
# Reconstruct the certificate order from the human-readable exact ranges.
runs=[(1,607),(1216,1316),(1318,1318),(1317,1317),(1319,1711),(2208,2208),
      (1104,1215),(608,608),(610,707),(709,709),(708,708),(710,1102),
      (1712,2207),(1103,1103),(2209,2209)]
assert [i for a,z in runs for i in range(a,z+1)] == b['cols']
assert [[list(n) for n in row] for row in pivots] == b['quotient_pivots']
result = {'field':p,'shape':[2210,2208],'q_order':'24*46 ascending; free index 1103 = 1','sides':{}}
for k in range(2):
 t=time.monotonic()
 ids=[i for i,w in enumerate(r) if i in s and w[2]==(k,)]
 n=1103
 B=A[ids,k*(n+1):(k+1)*(n+1)]
 assert B.shape==(n,n+1) and not A[ids,(1-k)*(n+1):(2-k)*(n+1)].any()
 U=B.copy()
 swaps=[]
 d=1
 for i in range(n):
    js=np.flatnonzero(U[i:,i]); assert len(js)
    m=i+int(js[0])
    if m!=i:
       U[[i,m]]=U[[m,i]]
       swaps.append([i,m]); d=-d
    u=int(U[i,i]); d=d*u%p
    x=U[i+1:,i]*pow(u,-1,p)%p
    U[i+1:,i:]=(U[i+1:,i:]-x[:,None]*U[i:i+1,i:])%p
 q=np.zeros(n+1,dtype=np.int64);q[n]=1
 for i in range(n-1,-1,-1):
    q[i]=(-int(U[i,i+1:]@q[i+1:])*pow(int(U[i,i]),-1,p))%p
 assert not np.any((B@q)%p)
 z={'physical_ids':ids,'q':q.tolist(),'row_swaps':swaps,'signed_det':d,
    'shared_dot':((A[1216:1218,k*(n+1):(k+1)*(n+1)]@q)%p).tolist(),
    'q_sha256_u16le':hashlib.sha256(q.astype('<u2').tobytes()).hexdigest()}
 result['sides'][str(k)]=z
 print('side',k,{name:z[name] for name in ('row_swaps','signed_det','shared_dot','q_sha256_u16le')},
       'wall',round(time.monotonic()-t,3),file=sys.stderr)
u=result['sides']['0']['shared_dot'];v=result['sides']['1']['shared_dot']
result['shared_det']=(u[0]*v[1]-u[1]*v[0])%p
result['reduced_det']=result['shared_det']*result['sides']['0']['signed_det']*result['sides']['1']['signed_det']%p
assert result['shared_det']==280 and result['reduced_det']==b['det']==182
print('shared det',result['shared_det'],'reduced det in fixed signed order',result['reduced_det'],file=sys.stderr)
line=json.dumps(result,separators=(',',':'))+'\n'
if opt.output: opt.output.write_text(line)
else: sys.stdout.write(line)
