"""Bind packed D8 pair data to the independently reconstructed archive.
This generator itself is not a Lean receipt. Its first-row identity is later
consumed by the existing exact packed product theorem, at the real marks.
"""
from pathlib import Path
from hashlib import sha256
from sys import argv
import numpy as np
P=1009
B=2**32
trace=Path(argv[1]).read_bytes()
assert sha256(trace).hexdigest()=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
ev={}
for line in trace.splitlines():
    w=line.split()
    if w[:1]==[b'kernel'] and ev: break
    if w[:1]==[b'mat']:
        key=w[1].decode(); r,c=map(int,w[2:4])
        ev[key]=np.asarray(w[4:],dtype=np.int64).reshape(r,c)
A,N=ev['input'],ev['basis']
assert A.shape==(437,494) and N.shape==(494,57)
assert np.array_equal(N[437:,:],np.eye(57,dtype=np.int64))
raw=N.astype('<u2').tobytes(order='C')
assert sha256(raw).hexdigest()==argv[2]
s=1
T=[]
for _ in range(49):
    s=s*48271%2147483647
    T.append(s%1009)
X,Y=[1]+T[:12],[1]+T[12:]
assert np.array_equal(A[0],(np.array(X)[:,None]*np.array(Y)[None,:]).reshape(-1)%1009)
S=A[0]@N
assert not np.any(S%1009)
def mk(n,seq):
    return sum(int(k)*n**i for i,k in enumerate(seq))
assert max(S)<B
q=S//1009
assert mk(B,S)==1009*mk(B,q)
s=(A[0,:4]@N[:4,:])
assert max(s)<B
text=Path(argv[4]).read_text()
for k,v in {'Y':','.join(map(str,Y[:4])),
            'Q':','.join(map(str,s//1009)),
            'R':','.join(map(str,s%1009))}.items():
    text=text.replace('{{'+k+'}}',v)
Path(argv[3]).write_text(text)
