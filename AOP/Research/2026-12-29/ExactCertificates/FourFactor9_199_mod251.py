import numpy as np, hashlib, time, sys
n,r,p,seed=9,199,251,20261229233504
if len(sys.argv)>1: n,r,p,seed=map(int,sys.argv[1:])
b=64
nr=n**4
npcols=r*(4*n-3)
q=min(nr,npcols)
mask=(1<<64)-1
x=seed
raw=np.ones((r,4,n),dtype=np.uint8)
for s in range(r):
  for j in range(4):
    for a in range(1,n):
      x=(x+0x9E3779B97F4A7C15)&mask
      z=((x^(x>>30))*0xBF58476D1CE4E5B9)&mask
      z=((z^(z>>27))*0x94D049BB133111EB)&mask
      raw[s,j,a]=(z^(z>>31))%p
print('parameters',n,r,p,seed,'ambient',nr,'tangent_cols',npcols,'minor',q,
      'points_sha256',hashlib.sha256(raw.tobytes()).hexdigest(),flush=True)
A=np.empty((q,q),dtype=np.float64)
ijk=np.array(np.unravel_index(np.arange(q),(n,n,n,n))).T
k=0
for s in range(r):
  v=[raw[s,i,ijk[:,i]].astype(np.int64) for i in range(4)]
  A[:,k]=(v[0]*v[1]*v[2]*v[3])%p
  k+=1
  for i in range(4):
    zz=np.ones(q,np.int64)
    for j in range(4):
      if j!=i: zz*=v[j]
    for a in range(1,n):
      if k==q: break
      A[:,k]=((ijk[:,i]==a)*zz)%p
      k+=1
    if k==q: break
  if k==q: break
H=hashlib.sha256()
for row in A:
  ij=row.astype(np.uint8)
  assert np.array_equal(ij,row)
  H.update(ij.tobytes())
print('minor_initial_modp_rowmajor_u8_sha256',H.hexdigest(),flush=True)
def rem(X):
    return X-np.floor(X/p)*p
det=1
pivhash=hashlib.sha256()
t=time.monotonic()
for k in range(0,q,b):
    e=min(k+b,q)
    for j in range(k,e):
        ids=np.flatnonzero(A[j:,j])
        if ids.size==0:
            print('singular_prefix_detected',j,'s',time.monotonic()-t,flush=True)
            raise SystemExit(1)
        i=j+int(ids[0])
        if i!=j:
            A[[i,j],:]=A[[j,i],:]
            det=-det
        z=int(A[j,j])
        assert 0<z<p
        pivhash.update(z.to_bytes(1,'little'))
        det=(det*z)%p
        v=pow(z,-1,p)
        if j>k and e<q:
            A[j,e:]=rem(A[j,e:]-A[j,k:j]@A[k:j,e:])
        A[j,j:]=rem(v*A[j,j:])
        assert A[j,j]==1
        if j+1<q and j+1<e:
            A[j+1:,j+1:e]=rem(A[j+1:,j+1:e]-A[j+1:,j:j+1]*A[j:j+1,j+1:e])
    if e<q:
        U=A[k:e,e:]
        for lo in range(e,q,192):
            hi=min(q,lo+192)
            A[lo:hi,e:]=rem(A[lo:hi,e:]-A[lo:hi,k:e]@U)
    if e%1024==0 or e==q:
        print('pivots',e,'seconds',round(time.monotonic()-t,3),flush=True)
print('RESULT',q,'det_mod_p',det,'pivot_values_sha256',pivhash.hexdigest(),'seconds',round(time.monotonic()-t,3),flush=True)
assert det
