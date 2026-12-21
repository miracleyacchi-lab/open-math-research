"""Bounded numeric check of the first nested BAND Gale representative only."""
import numpy as np, sys, re, json
from time import perf_counter
from pathlib import Path
from hashlib import sha256
R=Path(sys.argv[1]); out=Path(sys.argv[2]); p=1009
inp=next((R/'h3-durable-restart/sealed').glob('BandPairKernelActualRow0-*/inputs/BandPairPilotKernelTables.lean'))
src=next((R/'h3-durable-restart/sealed').glob('BandActualFront-*/inputs/BandRawCoordinates.lean'))
nt=inp.read_text(); assert '⟨13,13,95,34,1,0,32,950⟩' in src.read_text()
def digest(x): return sha256(x.read_bytes()).hexdigest()
N=np.array(sum([list(map(int,re.search(fr'def pairPilotNPart{i}\s*:[^\n]*?#\[([0-9,\s]+)\]',nt)[1].split(','))) for i in range(22)],[]),np.int64).reshape(169,34)
assert np.array_equal(N[135:],np.eye(34,dtype=np.int64))
def rref(M,lim=None):
 a=M.copy()%p; m,n=a.shape; pos=0;piv=[]
 for j in range(lim or n):
  nz=np.flatnonzero(a[pos:,j])
  if not len(nz): continue
  k=pos+int(nz[0]);a[[pos,k]]=a[[k,pos]]
  a[pos,j:]=a[pos,j:]*pow(int(a[pos,j]),-1,p)%p
  f=a[:,j].copy();f[pos]=0;a[:,j:]=(a[:,j:]-np.outer(f,a[pos,j:]))%p
  piv.append(j);pos+=1
  if pos==m: break
 return a,piv
t=perf_counter(); state=1
def draw():
 global state
 state=state*48271%2147483647
 return state%p
X=[];Y=[]
for i in range(135):
 X.append([1]+[draw() for _ in range(12)])
 Y.append([1]+[draw() for _ in range(12)])
X=np.array(X,np.int64);Y=np.array(Y,np.int64)
P=(X[:,:,None]*Y[:,None,:]).reshape(135,169)%p
# Old witness is consumed unchanged. No rerun of prior PLU/Lean receipt.
tags=[95,96,97,98,99,*range(12)]
groups=[]; d=95; o=0
for size in [12]*7+[11]:
 groups.append(list(range(d,d+5))+list(range(o,o+size)))
 d+=5;o+=size
assert (d,o)==(135,95) and tags==groups[0] and sorted(sum(groups,[]))==list(range(135))
Ks=[]; As=[]; pivots=[]
T=N.reshape(13,13,34)
for z in tags:
 C=np.concatenate([(T*Y[z][None,:,None]).sum(1)[1:],(T*X[z][:,None,None]).sum(0)[1:]])%p
 Q,j=rref(C); free=np.setdiff1d(np.arange(34),j);assert len(j)==24
 K=np.zeros((34,10),np.int64);K[free]=np.eye(10,dtype=np.int64);K[j]=-Q[:,free]%p
 assert not (C@K%p).any()
 As.append(C);Ks.append(K);pivots.append(j)
L=np.concatenate([np.eye(5,dtype=np.int64),np.random.default_rng(1).integers(0,p,(5,12),dtype=np.int64)],1)
def block(Ks,L):
 return np.concatenate([np.einsum('d,ij->dij',L[:,j],K).reshape(170,10) for j,K in enumerate(Ks)],1)%p
A=block(Ks,L); B=block(Ks[:-1],L[:,:-1])
assert np.array_equal(B,A[:,:160])
# Source: every pair/mark/arm coefficient remains unchanged on the retained 16 labels.
for v in [np.ones(160,dtype=np.int64), np.arange(160,dtype=np.int64)]:
 assert np.array_equal(B@v%p,A@np.pad(v,(0,10))%p)
t0=perf_counter(); ra=len(rref(A)[1]); ta=perf_counter()-t0
t0=perf_counter(); rb=len(rref(B)[1]); tb=perf_counter()-t0
np.savez_compressed(out/'pilot-gale.npz', x=X,y=Y,original_pair=P,pairN=N,labels=np.array(tags),
 localC=np.array(As),localK=np.array(Ks),local_pivots=np.array(pivots),L=L,big=A,small=B)
print(json.dumps(dict(input_hash=digest(inp),coord_spec_hash=digest(src),source_seed=1,source_lag=0,
 owner_rng_seed=1,owners_are_new_Gale_relation_not_original_BAND_weights=True,tested_labels=tags,
 partition=groups, big_shape=A.shape,big_rank=ra,small_shape=B.shape,small_rank=rb,
 exact_small_equals_big_column_restriction=True, original_pair_and_true_mark_kernels_held_fixed=True,
 small_actual_global_group_tested=False, numeric_only=True, other_groups_tested=0,
 seconds_big=ta,seconds_small=tb,seconds_total=perf_counter()-t),indent=2))
