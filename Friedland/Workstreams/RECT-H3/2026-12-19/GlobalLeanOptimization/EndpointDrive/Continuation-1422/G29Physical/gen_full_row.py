from pathlib import Path
import time,json,hashlib
import numpy as np
T=time.monotonic()
p=Path('h3-g29-rehydrate/arithmetic-input/split_6_7_0.json')
assert hashlib.sha256(p.read_bytes()).hexdigest()=="cc480f8f81b67e916a5a9defb2891945dc27bb535e1a31a94c6e4a84af12dbd5"
j=json.loads(p.read_text()); n=j['n']; m=n
A=np.zeros((n,n),dtype=np.int64)
for i,row in enumerate(j['rows']):
 for k,v in row:A[i,k]=v
U=np.concatenate([A,np.eye(n,m,dtype=np.int64)],axis=1)
for i in range(n):
 r=i+int(np.nonzero(U[i:,i])[0][0]); U[[i,r]]=U[[r,i]]
 U[i,i:]=(U[i,i:]*pow(int(U[i,i]),-1,1009))%1009
 for r in range(i+1,n):
  c=U[r,i]
  if c:U[r,i:]=(U[r,i:]-c*U[i,i:])%1009
X=np.zeros((n,m),dtype=np.int64)
for i in reversed(range(n)):X[i,:]=(U[i,n:]-U[i,i+1:n]@X[i+1:,:])%1009
d=np.eye(n,m,dtype=np.int64)
assert np.array_equal((A@X)%1009,d)
sel=1; beta=1<<25
assert int(X.max())<=1008
pack=lambda v: hex(sum(int(x)<<(25*i) for i,x in enumerate(v)))
root=Path('h3-publish-1422/G29Physical')
(root/'inverse807.u16le').write_bytes(X.astype('<u2').tobytes())
carry=((A@X-d)//1009)[sel,:]
assert 0<=int(carry.min()) and int(carry.max()) < 2**14
sums=[sum(v for k,v in j['rows'][sel])]
assert sums[0]*1023<beta
text=(root/'full_row.template').read_text()
word='\n'.join(f'  if j = {k} then {pack(X[k])} else' for (k,v) in j['rows'][sel])+'\n  0'
s=text.replace('WORDINPUT',word).replace('CARRYINPUT',pack(carry)).replace('S_MASK',pack([1023]*n)).replace('C_MASK',pack([16383]*n)).replace('SUM_BOUND',str(sums[0]))
(root/'src/G29Small67AXIRow1Full1422.lean').write_text(s)
print('seconds',time.monotonic()-T,'cols',m,'inverseSHA',hashlib.sha256((root/'inverse807.u16le').read_bytes()).hexdigest(),'maxCarry',int(carry.max()),'rowMass',sums[0])
