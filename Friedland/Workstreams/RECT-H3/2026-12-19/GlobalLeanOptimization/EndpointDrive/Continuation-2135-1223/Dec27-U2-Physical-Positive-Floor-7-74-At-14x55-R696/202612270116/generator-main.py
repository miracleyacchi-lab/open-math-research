import os
for k in ['OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS']:os.environ[k]='1'
import numpy as np, json,time,hashlib,sys,itertools
from pathlib import Path
D=Path(__file__).resolve().parent
p=1009; seed=202612270116;n=696;a=14;b=55; dim=74
# Immutable literal arrays are proof inputs; checking Lean will not trust the PRNG or Python.
def rref_kernel(A):
 A=(A%p).astype(np.int64).copy();m,n=A.shape;i=0;pivs=[];obs=[]
 for j in range(n):
  hit=np.flatnonzero(A[i:,j])
  if not hit.size:continue
  row=int(i+hit[0]);obs.append(row)
  if row!=i:A[[i,row]]=A[[row,i]]
  piv0=int(A[i,j]);A[i,i*0+j:]=A[i,j:]*pow(piv0,-1,p)%p
  mask=np.flatnonzero(A[:,j]);mask=mask[mask!=i]
  A[mask,j:]=(A[mask,j:]-A[mask,j,None]*A[i,None,j:])%p
  pivs.append(j);i+=1
  if i==m:break
 free=np.array([j for j in range(n) if j not in set(pivs)],dtype=np.int64)
 N=np.zeros((n,len(free)),dtype=np.int64)
 N[free,np.arange(len(free))]=1
 if i and len(free):N[np.array(pivs)]=-A[:i,free]%p
 return i,N,np.array(pivs,dtype=np.int64),np.array(obs,dtype=np.int64)
def detsmall(A):
 if A.shape==(3,3): 
  a,b,c=A[0];d,e,f=A[1];g,h,i=A[2];return int((a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g))%p)
 raise ValueError
def pin(b):return hashlib.sha256(b).hexdigest()
def stamp(msg):print(round(time.monotonic()-start,3),msg,flush=True)
start=time.monotonic(); out=D/('candidate-'+str(seed));out.mkdir(exist_ok=True)
if (out/'receipt.json').exists():print('already exists; no rerun',flush=True);sys.exit(0)
rng=np.random.default_rng(seed)
x=rng.integers(0,p,(n,a),dtype=np.int64);y=rng.integers(0,p,(n,b),dtype=np.int64)
evalM=(y[:,:,None]*x[:,None,:]%p).reshape(n,a*b)
rank,U,pivot,steps=rref_kernel(evalM);assert rank==696 and U.shape==(770,74) and not (evalM@U%p).any();stamp('actual entire mark map rank696/kernel74')
flat=U.reshape(b,a,dim)
planes=[];extra={}
for i in range(74):
 # left: y-index j fixed, right: x-index v fixed.
 left=np.einsum('jvu,v->ju',flat,x[i],optimize=True)%p
 right=np.einsum('jvu,j->vu',flat,y[i],optimize=True)%p
 pol=np.vstack([left,right])
 k,N,pv,sw=rref_kernel(pol)
 assert k==67 and N.shape==(74,7) and not (pol@N%p).any()
 planes.append(N);extra['ownerPiv'+str(i)]=pv;extra['ownerSw'+str(i)]=sw
planes=np.stack(planes);stamp('74 native 7-column owner polar planes, row rank67 each')
ranges=[((74*j)//7,(74*(j+1))//7)for j in range(7)]
SIdx=[1,3,5,6];RIdx=[0,2,4]
sender=[];quot=[]
for idx in SIdx:
 lo,hi=ranges[idx]; T=np.concatenate(planes[lo:hi],axis=1);k,N,pv,sw=rref_kernel(T);assert k==74 and N.shape==(77,3) and not (T@N%p).any()
 sender.append(np.stack([planes[lo+l]@N[7*l:7*(l+1)]%p for l in range(11)]));extra['senderZ'+str(idx)]=N;extra['senderPiv'+str(idx)]=pv;extra['senderSw'+str(idx)]=sw
for idx in RIdx:
 lo,hi=ranges[idx]; T=np.concatenate(planes[lo:hi],axis=1);k,N,pv,sw=rref_kernel(T.T);assert k==70 and N.shape==(74,4) and not (N.T@T%p).any()
 quot.append(N.T);extra['receiverPiv'+str(idx)]=pv;extra['receiverSw'+str(idx)]=sw
stamp('four true 3D sender kernels and three independent 4D receiver quotients')
G=np.zeros((7,74),dtype=np.int64)
for z,(lo,hi) in enumerate(ranges):G[z,lo:hi]=1
cov=[]
for j in range(3):
 T=np.stack([quot[j]@v%p for v in sender[j]]) # 11 of 4x3
 picks=rng.integers(0,p,11,dtype=np.int64);s=sum(v*c for v,c in zip(T,picks))%p
 k,W,pv,sw=rref_kernel(s.T);assert k==3 and W.shape==(4,1) and not (W.T@s%p).any()
 G[RIdx[j],slice(*ranges[SIdx[j]])]=picks
 q=W.T@quot[j]%p;extra['lastReceiverLine'+str(j)]=q
 cov.append(np.stack([(q@v%p)[0] for v in sender[3]]))
 for name,v in [('choice',picks),('first3map',s),('left1',W)]:extra[name+str(j)]=v
for slots in itertools.product(range(11), repeat=3):
 L=np.stack([cov[j][slots[j]] for j in range(3)])
 v=detsmall(L)
 if v:break
else:raise ValueError('no chosen last physical single slots')
for j,l in enumerate(slots):G[RIdx[j],ranges[6][0]+l]=1
assert all(not G[z,:74*z//7].any() for z in range(7));stamp(('full true three rows: fixed last slots, determinant',slots,L.tolist(),v))
# Direct independent numerical check at once on the entire actual selected polynomial coefficient bank (518x518).
raw=np.block([[G[j,i]*planes[i]%p for i in range(74)]for j in range(7)])
k,zero,pv,sw=rref_kernel(raw);assert k==518 and zero.shape==(518,0);stamp('direct independently assembled supported bank rank=518 of 518')
data={'x':x,'y':y,'G':G,'whole696kernel':U,'wholePivotCols':pivot,'wholeRowSw':steps,'planes':planes,'receiverQuot':np.stack(quot),'senderComponents':np.stack(sender),'lastRows':L,'whole518RowSw':sw,**extra}
for name,bits in data.items():
 f=out/(name+'.npy');arr=np.asarray(bits,dtype='<u2')
 with f.open('xb')as o:np.save(o,arr,allow_pickle=False)
f=out/'receipt.json'
doc={'status':'numerical true same-field original-input witness; not Lean-accepted','a':14,'b':55,'c':630,'r':696,'prime':1009,'e':'Fin 74 → first 74 original marks in Fin696','rng_seed':seed,'ranges':ranges,'last_slots':slots,'last_matrix':L.tolist(),'last_det':v,'raw_rank':k,'core_pins':{name:pin((out/(name+'.npy')).read_bytes())for name in ['x','y','G','whole696kernel','planes','lastRows']},'wall_seconds':time.monotonic()-start}
f.write_text(json.dumps(doc,indent=2,sort_keys=True)+'\n');print(f.read_text())
