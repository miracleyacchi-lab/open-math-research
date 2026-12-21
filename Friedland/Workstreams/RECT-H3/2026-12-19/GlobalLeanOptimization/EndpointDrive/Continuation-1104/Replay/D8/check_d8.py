"""Independent exact replay of the D8 physical matrices and rank profile.
NumPy int64 products are exact here: each dot has at most 494 terms <1009^2.
This is finite evidence and a certificate generator, not Lean evidence.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from sys import argv
import json
import numpy as np

P = 1009
a,b,c,seed,lag = 13,38,375,1,0
L = a+b-2
R = (a*b*c + L+c-1)//(L+c)
E,f = a*b-R,a*b-R-L
nw = (c*f+L-1)//L
assert (R,L,E,f,nw,R-c-nw)==(437,49,57,8,62,0)
trace = Path(argv[1]).read_bytes()
assert sha256(trace).hexdigest() == '9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
events, windows, records = {}, {}, {}
for line in trace.splitlines():
    token = line.split()
    if token[0] == b'kernel':
        key = token[1].decode(), int(token[2])
        assert key not in events
        events[key] = {}
    elif token[0] == b'mat':
        typ,m,n = token[1].decode(), int(token[2]),int(token[3])
        assert typ not in events[key]
        events[key][typ] = np.asarray(token[4:],dtype=np.int64).reshape(m,n)
    elif token[0] == b'window':
        j,*shape = map(int,token[1:])
        assert j not in windows
        windows[j] = shape
    else:
        assert token[0] in (b'pivot',b'elim')
state = seed
def draw(modulus):
    global state
    state = state*48271 % 2147483647
    return state % modulus

def echelon(M):
    """Unrelated pivot selection: choose the last eligible row, not the first."""
    A = M.copy()
    m,n = A.shape
    pi = np.arange(m,dtype=np.int64)
    piv = []
    for j in range(n):
        k = len(piv)
        idx = np.flatnonzero(A[k:,j])
        if len(idx)==0:
            continue
        i = k + int(idx[-1])
        A[[k,i]] = A[[i,k]]
        pi[[k,i]] = pi[[i,k]]
        coeff = pow(int(A[k,j]), -1, P)
        A[k,j:] = A[k,j:]*coeff%P
        A[k+1:,j:] = (A[k+1:,j:] - A[k+1:,j:j+1]*A[k,j:])%P
        piv.append(j)
    return pi[:len(piv)].tolist(),piv

def digest(A):
    return sha256(A.astype('<u2').tobytes(order='C')).hexdigest()

def consume(key, want):
    assert key not in records
    A,N = events[key]['input'],events[key]['basis']
    assert np.array_equal(A,want),key
    rows,cols = echelon(A)
    fre = sorted(set(range(A.shape[1])) - set(cols))
    assert len(rows) == len(cols) and len(set(rows))==len(rows)
    assert N.shape == (A.shape[1],len(fre)),key
    assert np.array_equal(N[fre,:],np.eye(len(fre),dtype=np.int64)),key
    assert not np.any((A@N)%P),key
    records[key] = {
        'input_shape': list(A.shape), 'kernel_shape': list(N.shape),
        'pivot_rows': rows, 'pivot_cols': cols, 'free_cols': fre,
        'physical_matrix_u16le_sha256': digest(A), 'kernel_u16le_sha256': digest(N)
    }
    return N

X,Y = np.ones((R,a),dtype=np.int64), np.ones((R,b),dtype=np.int64)
for t in range(R):
    X[t,1:] = [draw(P) for _ in range(a-1)]
    Y[t,1:] = [draw(P) for _ in range(b-1)]
N = consume(('pairs',0),(X[:,:,None]*Y[:,None,:]).reshape(R,a*b)%P)
assert N.shape == (a*b,E)
W = N.reshape(a,b,E)
def arm(t):
    return np.concatenate((np.einsum('abe,b->ae',W,Y[t])[1:],
                           np.einsum('abe,a->be',W,X[t])[1:]))%P

lo=hi=d=0
live={}
Z=np.zeros((R,c),dtype=np.int64)
Z[:c]=np.eye(c,dtype=np.int64)
assert R==c+nw
windows_out=[]
for j in range(nw):
    end = min(c,((j+1)*L+lag+f-1)//f)
    cut = c if j+1==nw else max(0,((j+1)*L-lag)//f)
    D=d+(end-hi)*f
    assert windows[j]==[lo,hi,end,cut,d,D]
    assert 0<=lo<=hi<=end<=c and lo<=cut<=end
    V=np.zeros((E,D),dtype=np.int64)
    for i in range(lo,end):
        if i>=hi:
            live[i]=consume(('slice',i),arm(i))
        assert live[i].shape==(E,d if i<hi else f)
        weight = 1+draw(P-1)
        Z[c+j,i]=weight
        offset=0 if i<hi else d+(i-hi)*f
        V[:,offset:offset+live[i].shape[1]]+=weight*live[i]
    B=consume(('window',j),arm(c+j)@(V%P)%P)
    windows_out.append([lo,hi,end,cut,d,D,B.shape[1]])
    assert B.shape[1]+(c-end)*f <= (nw-j-1)*L
    if j+1==nw:
        assert B.shape[1]==0 and end==c
        break
    for i in range(cut,end):
        offset=0 if i<hi else d+(i-hi)*f
        live[i]=live[i]@B[offset:offset+live[i].shape[1],:]%P
    for i in range(lo,cut):
        del live[i]
    lo,hi,d=cut,end,B.shape[1]
assert set(records)==set(events)
assert len(records)==1+c+nw and max(w[5] for w in windows_out)==56
out = {'field':P, 'dimensions':[a,b,c,R,L,E,f], 'seed':seed,'lag':lag,
       'raw_u16le_sha256':{'X':digest(X),'Y':digest(Y),'Z':digest(Z)},'windows':windows_out,
       'ranks':{f'{s}:{i}':item for (s,i),item in records.items()}}
Path(argv[2]).write_text(json.dumps(out,sort_keys=True,separators=(',',':'))+'\n')
print(f'PASS physical matrices: 1 pair, {c} slices, {nw} windows, peak {max(w[5] for w in windows_out)}, terminal zero')
print(f'PASS all {len(records)} AN/free-coordinate/pivot-rank checks with independent last-row elimination')
print('first window (lo,hi,end,cut,carry,columns,kernel):',windows_out[0])
print('window (columns, kernel) multiplicities:',sorted(Counter((w[5],w[6]) for w in windows_out).items()))
print('X,Y,Z SHA-256 (row-major little-endian uint16):',out['raw_u16le_sha256'])
