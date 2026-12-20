"""Reconstruct each pilot matrix from the original physical marks independently.
Verify the connection to the row-op trace (not a Lean kernel receipt).
Run with the fixed pilot-trace.txt from CompactHandoffAndLiteralPilots."""
from pathlib import Path
from sys import argv
from hashlib import sha256
import numpy as np
P=1009
raw=Path(argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='f9e980605de695d7374f112b6cc6305077945cc895f4540a0d6794a52021641a'
events={}
windows={}
for row in raw.splitlines():
    q=row.split()
    if q[0]==b'kernel':
        key=(q[1].decode(),int(q[2]));assert key not in events;events[key]={}
    elif q[0]==b'mat':
        kind=q[1].decode();m,n=map(int,q[2:4]);assert kind not in events[key]
        events[key][kind]=np.array(list(map(int,q[4:])),dtype=np.int64).reshape(m,n)
    elif q[0]==b'window':
        j,*shape=map(int,q[1:]);assert j not in windows;windows[j]=tuple(shape)
a,b,c,r,L,E,f=13,13,95,135,24,34,10
state=1
def draw(maximum):
    global state
    state=state*48271%2147483647
    return state%maximum
used=set()
def consume(key,want):
    assert key not in used
    used.add(key)
    assert np.array_equal(events[key]['input'],want),key
    return events[key]['basis']
X=np.ones((r,a),dtype=np.int64)
Y=np.ones((r,b),dtype=np.int64)
for t in range(r):
    X[t,1:]=[draw(P) for _ in range(a-1)]
    Y[t,1:]=[draw(P) for _ in range(b-1)]
N=consume(('pairs',0),(X[:,:,None]*Y[:,None,:]).reshape(r,a*b)%P)
assert N.shape==(a*b,E)
W=N.reshape(a,b,E)
def arm(t):
    return np.concatenate((np.einsum('abe,b->ae',W,Y[t])[1:],
                           np.einsum('abe,a->be',W,X[t])[1:]))%P
n=(c*f+L-1)//L
lo=hi=d=0;live={}
Z=np.zeros((r,c),dtype=np.int64);Z[:c,:]=np.eye(c,dtype=np.int64);Z[c+n:,0]=1
for j in range(n):
    end=min(c,((j+1)*L+f-1)//f)
    cut=c if j+1==n else ((j+1)*L)//f
    D=d+(end-hi)*f
    assert windows[j]==(lo,hi,end,cut,d,D)
    V=np.zeros((E,D),dtype=np.int64)
    for i in range(lo,end):
        if i>=hi:
            live[i]=consume(('slice',i),arm(i))
            assert live[i].shape==(E,f)
        weight=1+draw(P-1)
        Z[c+j,i]=weight
        offset=0 if i<hi else d+(i-hi)*f
        V[:,offset:offset+live[i].shape[1]]+=weight*live[i]
    B=consume(('window',j),arm(c+j) @ (V%P)%P)
    assert B.shape[0]==D
    if j+1==n:
        assert B.shape[1]==0 and end==c
        break
    for i in range(cut,end):
        offset=0 if i<hi else d+(i-hi)*f
        live[i]=live[i] @ B[offset:offset+live[i].shape[1],:] % P
    for i in range(lo,cut):
        del live[i]
    lo,hi,d=cut,end,B.shape[1]
assert used==set(events)
assert list(Z[c,:3])==[673,894,825] and list(Z[c+39,93:])==[322,790]
print('PASS independent literal-input match: 1 pair matrix, 95 initial slices, 40 C*V windows')
print('same archived seed/layout; terminal zero; no Lean endpoint certification implied')
