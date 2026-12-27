"""Independent, full (not random vector) verification of genuine 5,022² LU
against original rows. Every integer natural dot-product coefficient is
<2^32. No singularity test or floating point in this pass. 32-bit base
positions supply the future kernel packed-row equation, no handwave."""
from pathlib import Path
import numpy as np,struct,hashlib
d=Path(__file__).resolve().parent/'n4-41-lu';raw=d/'nonzero-5022-minor.u16';f=raw.open('rb');N=5022;p=1009
A=np.memmap(d/'A.u16',dtype=np.uint16,mode='r',shape=(5043,N));perm=np.fromfile(f,np.int32,N);assert len(set(perm.tolist()))==N and max(perm)<5043
U=[];R=[];LU=[];nmult=0;ncoef=0;nr=0
out=(d/'quotient-row-aligned-5022.u32').open('wb')
for i in range(N):
 left,end=struct.unpack('<ii',f.read(8));l=np.fromfile(f,'<u2',i-left+1);u=np.fromfile(f,'<u2',end-i+1);assert l[-1]==1 and u[0] and end<N and (l<p).all() and (u<p).all()
 U.append(int.from_bytes(u.astype('<u4').tobytes(),'little'));R.append(end);L=np.flatnonzero(l)
 assert len(L)*1008**2<2**32
 s=sum(int(l[j])*(U[left+j]<<(32*int(j))) for j in L);r=max(R[left+j] for j in L)
 digs=np.frombuffer(s.to_bytes(4*(r-left+1),'little'),'<u4');a=A[perm[i]];assert not a[:left].any() and not a[r+1:].any()
 assert np.array_equal(digs%p,a[left:r+1]);q=(digs-a[left:r+1])//p
 target=int.from_bytes(a[left:r+1].astype('<u4').tobytes(),'little');quot=int.from_bytes(q.astype('<u4').tobytes(),'little')
 assert s==target+p*quot
 out.write(struct.pack('<ii',left,r));out.write(q.astype('<u4').tobytes());nmult+=len(L);ncoef+=len(digs);nr+=int((digs%p!=0).sum())
out.close();assert not f.read()
print(f'all {N*N} coefficients including structural zero outside support; {N}/{N} exact integer row identities, {N}/{N} nonzero diagonal, {nmult} packed scalars, {ncoef} explicit product digits, {nr} native nonzeros')
for name in ['charts.npz','nonzero-5022-minor.u16','quotient-row-aligned-5022.u32']:
 g=d/name;print(name,g.stat().st_size,hashlib.file_digest(g.open('rb'),'sha256').hexdigest())
