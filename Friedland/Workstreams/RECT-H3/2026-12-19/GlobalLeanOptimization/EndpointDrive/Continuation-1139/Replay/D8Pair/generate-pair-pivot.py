"""Exact auxiliary D8 prefix-pivot certificate. No Lean acceptance implied.
Jointly it gives P*[P^-1 | N_top] = [I | -A_free] mod 1009, so pivot and
annihilation checks may share each physical row and compressed product.
"""
from pathlib import Path
import sys,json,gzip
from hashlib import sha256
import numpy as np
p=1009
trace=Path(sys.argv[1]).read_bytes()
assert sha256(trace).hexdigest()=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
ev={}
for line in trace.splitlines():
    t=line.split()
    if t[:1]==[b'kernel'] and ev: break
    if t[:1]==[b'mat']:
        ev[t[1].decode()]=np.asarray(t[4:],dtype=np.int64).reshape(int(t[2]),int(t[3]))
A,N=ev['input'],ev['basis']
pref=A[:,:437]
I=np.eye(437,dtype=np.int64)
Am=np.concatenate((pref,I),axis=1)
for i in range(437):
    q=i+int(np.flatnonzero(Am[i:,i])[0])
    if q!=i: Am[[i,q]]=Am[[q,i]]
    Am[i,:]=Am[i,:]*pow(int(Am[i,i]),-1,p)%p
    v=Am[:,i].copy();v[i]=0
    Am=(Am-v[:,None]*Am[i:i+1,:])%p
assert np.array_equal(Am[:,:437],I)
J=Am[:,437:]
assert np.array_equal(pref@J%p,I)
assert np.array_equal(J@pref%p,I)
W=np.concatenate((J,N[:437,:]),axis=1)
C=np.concatenate((I,-A[:,437:]%p),axis=1)
assert np.array_equal(pref@W%p,C)
out=Path(sys.argv[2]); out.mkdir(parents=True,exist_ok=True)
jb=J.astype('<u2').tobytes(order='C')
(out/'pair-prefix-inverse.u16le.gz').write_bytes(gzip.compress(jb,compresslevel=9,mtime=0))
data={'rank_dim':437,'free_dim':57,'matrix_order':'row-major, unsigned uint16 little endian',
      'inverse_sha256':sha256(jb).hexdigest(),
      'kernel_pivot_sha256':sha256(N[:437,:].astype('<u2').tobytes(order='C')).hexdigest(),
      'physical_pivot_sha256':sha256(pref.astype('<u2').tobytes(order='C')).hexdigest(),
      'combined_left_sha256':sha256(W.astype('<u2').tobytes(order='C')).hexdigest(),
      'combined_right_sha256':sha256(C.astype('<u2').tobytes(order='C')).hexdigest(),
      'packed_base':2**32,'raw_digit_upper_bound_strict':437*1009*1024,
      'classification':'independently checked numeric input, not a Lean proof'}
assert data['raw_digit_upper_bound_strict']<data['packed_base']
(out/'pair-prefix-report.json').write_text(json.dumps(data,indent=2)+'\n')
print('PASS two-sided prefix inverse; augmented right product on original pair matrix')
print(data)
