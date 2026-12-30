#!/usr/bin/env python3
"""Exact immutable set join of planning candidate R3 and prior positive DP29 witnesses.
No predicate re-evaluation, no new rank or Lean proof; no actual residual count claim.
"""
import hashlib,json,sys
from pathlib import Path
from collections import Counter
r2,r3,dp,out=map(Path,sys.argv[1:5])
expected_hash=['93452ae7eb1ffea320b33d146e2bbfd44795a96a33c237e5b368e0a4a8df6764','55a326e9f23770e3078be4b7239e5c2c54384e85a0391d478b529e98df37ef99','60e9d697f28d4e5ba25146dd761eab1b915329cc8bf4cd698fd406a7ce3eaad4']
A=[]
for p,h in zip([r2,r3,dp],expected_hash):
 raw=p.read_bytes(); assert hashlib.sha256(raw).hexdigest()==h,(p,h)
 A.append(json.loads(raw))
 print(p.name,len(A[-1]),h)
R2,R3,D=A
R2m={tuple(x[:4]):x[4] for x in R2};R3m={tuple(x[:4]):x[4] for x in R3};Dm={tuple(x[:4]):x[4] for x in D}
assert len(R2m)==len(R2)==170476 and len(R3m)==len(R3)==112756 and len(Dm)==len(D)==100469
assert all(R2m[k]==e for k,e in R3m.items()) and all(R2m[k]==e for k,e in Dm.items())
assert all(a*b-r==e and (a*b*c+a+b+c-3)//(a+b+c-2)==r for (a,b,c,r),e in R2m.items())
assert all(c+6<=2*(a+b-2) and k in (2,3,4) and w.startswith('0x') for a,b,c,r,e,k,w in D)
inter=set(R3m)&set(Dm);new=[x for x in R3 if tuple(x[:4]) not in Dm]
print('R3 intersection DP29 positive',len(inter));print('DP29 outside R3',len(Dm)-len(inter));print('combined planning remainder',len(new))
print('combined remainder top/mid',dict(Counter('mid' if c+6<=2*(a+b-2) else 'top' for a,b,c,r,e in new)))
print('DP29 intersection by k',dict(Counter(k for a,b,c,r,e,k,w in D if (a,b,c,r) in inter)))
print('combined remainder by a',dict(sorted(Counter(x[0] for x in new).items())))
print('last3 membership',[(x,tuple(x) in R3m,tuple(x) in Dm,any(tuple(y[:4])==tuple(x) for y in new)) for x in [[25,25,125,452],[25,25,124,451],[27,27,154,545]]])
raw=json.dumps(new,separators=(',',':')).encode()+b'\n';out.write_bytes(raw);print('remainder sha256',hashlib.sha256(raw).hexdigest())
