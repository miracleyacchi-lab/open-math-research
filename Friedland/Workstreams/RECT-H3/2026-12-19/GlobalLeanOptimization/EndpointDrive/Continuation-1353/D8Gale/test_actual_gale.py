from pathlib import Path
from hashlib import sha256
import sys,json
import numpy as np
from time import perf_counter
p=1009
reuse = '--reuse-by-size' in sys.argv[3:]
cert = '--certificates' in sys.argv[3:]
certs={}
trace=Path(sys.argv[1]); digest=sha256(trace.read_bytes()).hexdigest()
assert digest=='9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830'
def rref(a):
 a=a.copy()%p; m,n=a.shape; k=0; piv=[]
 for c in range(n):
  if k==m: break
  ix=np.flatnonzero(a[k:,c])
  if not ix.size: continue
  s=k+ix[0];a[[k,s]]=a[[s,k]]
  a[k,c:]=a[k,c:]*pow(int(a[k,c]),-1,p)%p
  a[:,c:]=(a[:,c:]-np.outer(a[:,c]*(np.arange(m)!=k),a[k,c:]))%p
  piv.append(c); k+=1
 return a,piv
def kernel(a):
 m,n=a.shape; b,js=rref(a); fs=np.setdiff1d(np.arange(n),js)
 K=np.zeros((n,len(fs)),dtype=np.int64)
 K[fs]=np.eye(len(fs),dtype=np.int64);K[js]=(-b[:len(js),fs])%p
 assert not np.any(a@K%p)
 return K
t=perf_counter(); state=1
def draw():
 global state
 state=state*48271%2147483647
 return state%1009
X=[];Y=[]
for _ in range(437):
 X.append([1]+[draw() for _ in range(12)])
 Y.append([1]+[draw() for _ in range(37)])
X=np.array(X);Y=np.array(Y)
P=(X[:,:,None]*Y[:,None,:]).reshape(437,494)%p
N=None
with trace.open() as f:
 assert next(f).strip()=='kernel pairs 0'
 l=next(f).split(); assert l[:4]==['mat','input','437','494']
 assert np.array_equal(P,np.array(l[4:],dtype=np.int64).reshape(437,494))
 for l in f:
  if l.startswith('mat basis '):
   _,_,r,c,*a=l.split();assert (r,c)==('494','57')
   N=np.array(a,dtype=np.int64).reshape(494,57);break
assert N is not None and not np.any(P@N%p)
assert len(rref(P)[1])==437 and len(rref(N)[1])==57
N3=N.reshape(13,38,57)
Ks=[]
for x,y in zip(X,Y):
 A1=np.einsum('ijk,j->ik',N3,y)[1:]
 A2=np.einsum('ijk,i->jk',N3,x)[1:]
 Ks.append(kernel(np.concatenate([A1,A2])%p))
assert all(k.shape==(57,8) for k in Ks)
prep=perf_counter()-t
# One global partition and one common physical mark roster. L rows supported on
# this block, with a literal identity on its donor labels.
groups=[];o=0;d=375
for dd,oo,nn in [(8,49,3),(2,12,19)]:
 for _ in range(nn):
  groups.append((dd,oo,list(range(d,d+dd))+list(range(o,o+oo))))
  d+=dd;o+=oo
assert (o,d)==(375,437) and sorted(sum([g[2] for g in groups],[]))==list(range(437))
records=[]
for seed in (1,2):
 rng=np.random.default_rng(seed); start=perf_counter(); rows=[]; coefs={}
 for d,o,tags in groups:
  if not reuse or (d,o) not in coefs: coefs[d,o]=rng.integers(0,p,(d,o),dtype=np.int64)
  L=np.concatenate([np.eye(d,dtype=np.int64),coefs[d,o]],axis=1)
  A=np.concatenate([np.einsum('d,ij->dij',L[:,s],Ks[z]).reshape(d*57,8) for s,z in enumerate(tags)],axis=1)%p
  _,q=rref(A)
  if cert and d not in certs and len(q)==A.shape[1]:
   _,rowsel=rref(A.T)
   S=A[rowsel]
   n=S.shape[0]; I=np.eye(n,dtype=np.int64)
   H,piv=rref(np.concatenate([S,I],axis=1))
   assert piv==list(range(n)) and np.array_equal(H[:,:n],I)
   inv=H[:,n:]
   assert np.array_equal(inv@S%p,I)
   certs[d]=(A, np.array(rowsel), inv, np.array(tags), L)
  rows.append(dict(d=d,o=o,labels=tags,owner_coeffs=L[:,d:].tolist(),shape=list(A.shape),rank=len(q)))
 records.append(dict(seed=seed,tests=rows,time=perf_counter()-start))
 print(seed, [(r['shape'],r['rank']) for r in rows],flush=True)
 if all(r['shape'][1]==r['rank'] for r in rows): break
Path(sys.argv[2]).write_text(json.dumps(dict(trace_sha=digest,prep_time=prep,prime=p,
  pair_rank=437,reuse_by_size=reuse,pair_nullity=57,marked_nullities=[8]*437,seeds=records),separators=(',',':'))+'\n')

if cert:
 assert reuse and len(certs)==2
 kw=dict(raw_x=X.astype(np.uint16),raw_y=Y.astype(np.uint16),pair_basis=N.astype(np.uint16))
 for d,(A,r,I,t,L) in certs.items():
  kw.update({key+str(d):v.astype(np.uint16) for key,v in zip(
    ['block','rows','inverse','labels','relation'],(A,r,I,t,L))})
  for j,i in enumerate(t): kw[f'local_basis{d}_{j}']=Ks[i].astype(np.uint16)
 np.savez_compressed(str(Path(sys.argv[2]).with_suffix('.npz')),**kw)
