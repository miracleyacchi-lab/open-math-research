import numpy as np
from pathlib import Path
import hashlib
D=Path(__file__).resolve().parent
P=Path('h3-publish-1353/D8Gale/gale-actual-reuse-cert.npz')
assert hashlib.sha256(P.read_bytes()).hexdigest()=='094b486810b10d94db109098e29d8443bda0f07397ef6cca0aa7ee96d807593a'
d=np.load(P)
assert list(d['rows8'])==list(range(456))
U=d['inverse8'][0].astype(np.int64).reshape(8,57)
L=d['relation8'].astype(np.int64)
Q=[]
for t in range(57):
 h=d[f'local_basis8_{t}'].astype(np.int64)
 p=((L[:,t]@U)%1009)@h
 assert (p%1009).tolist()==[int(t==0 and k==0) for k in range(8)]
 Q.append(p//1009)
assert max(map(max,Q))<2**17
def pack(a,n): return hex(sum(int(x)<<(i*n) for i,x in enumerate(a)))
s=(D/'D8LargeRelationFactoredRow1445.template').read_text()
(D/'D8LargeRelationFactoredRow1445.lean').write_text(s.replace('@U@',pack(U.flatten(),10)).replace('@Q@','#['+','.join(pack(q,17) for q in Q)+']'))

name='D8LargeRelationDonorEight1445'
s=(D/(name+'.template')).read_text()
(D/(name+'.lean')).write_text(s.replace('@U@',pack(U.flatten(),10)).replace('@Q@','#['+','.join(pack(q,17) for q in Q)+']'))
