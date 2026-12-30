#!/usr/bin/env python3
"""Recover only the fixed selected correction certificate, not the old rank.
No sender-radial computation; no new row or seed search. J,F are recovered
with the exact original deterministic first-nonzero echelon algorithm.
Outputs are raw data, not proof; every matrix equation is later Lean-checked.
"""
import csv,hashlib,json,sys
from pathlib import Path
import numpy as np
from qr_fixed_bank_inverse import actual_block,kernel,inverse,P
ROOT=Path(__file__).resolve().parent
SRC=ROOT.parent/'h3-dot-parent-restores/H3_V24_Direct1146/numeric'
OUT=ROOT/'qr-fixed-minimal-v3'
expected={'ranksQ.cpp':'36639c94779ee78d528516dfac5c987ea1b3b09ca1e2ec38139bf38bd334b719','ranksQ.csv':'60a5049e46f04511e864bd471d18e21444be399b55bf00fcadac168e5273968c','pivotsQ.txt':'f20258d859d9be898b921eec327abb4583a3518f1065fe5dfc2716965157bb71'}
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
for name,h in expected.items(): assert sha(SRC/name)==h
assert sha(ROOT/'FA-QR-bank-original-full.json')=='93640f57723805b1a5fef4c1de0285db97058fa58521187cc531162e4ecd430a'
ids=[0,2,3,6,7,9,12,13,14,15]
lines=(SRC/'ranksQ.csv').read_text().splitlines()[1:];piv=(SRC/'pivotsQ.txt').read_text().splitlines()
assert hashlib.sha256(''.join(lines[i]+'\n'+piv[i]+'\n' for i in ids).encode()).hexdigest()=='fad573196d2d9470837b3fb3a099a9f58f4f995e69c8ca4d57fdb3dc264a5e16'
records={r['index']:r for r in json.loads((ROOT/'FA-QR-bank-original-full.json').read_text())}
def run(idx):
 assert idx in ids
 rec=records[idx]; raw=list(map(int,lines[idx].split(',')));old=list(map(int,piv[idx].split()))
 assert raw[:9]==rec['p'] and raw[9:13]==[rec['seed'],rec['dprime'],rec['rows'],rec['columns']]
 assert old[0]==idx and old[1:]==rec['selectedPhysicalRows'] and len(set(old[1:]))==len(old)-1
 a,k,n,h,s,m,gH,t,same=rec['p'];seed=rec['seed'];d=rec['dprime'];H=rec['columns'];assert seed==1 and H==d*gH
 X,Y,z=actual_block(a,n,h,s,seed)
 RX,RY=(X.copy(),Y.copy()) if same else actual_block(a,m,gH,t,z)[:2]
 N=len(X);C=(RX[:,:,None]*RY[:,None,:]).reshape(len(RX),a*m);cp=0 if same else 1
 if t:
  row=np.zeros((1,a*m),np.int64);row[0,cp*m]=1;C=np.vstack([C,row])
 A0=(X[:,:,None]*Y[:,None,:]).reshape(N,a*n)[:,[i*n+j for i in range(k,a) for j in range(s,n)]]
 J,pA,_=kernel(A0.T,d);F,pB,_=kernel(C,gH)
 fA=[i for i in range(N) if i not in pA];fB=[i for i in range(a*m) if i not in pB]
 invA=inverse(A0[pA,:]);invB=inverse(C.T[pB,:])
 desc=[]
 for l in range(N):
  for u in range(m):desc.append((0,l,0,0,0,0,u))
  if same:
   for w in range(a):desc.append((1,l,0,0,0,w,0))
 for i in range(k):
  for j in range(s,n):
   for u in range(m):desc.append((2,0,i,j,i,i,u))
   if t and i==cp:
    for w in range(a):
     if w!=i:desc.append((3,0,i,j,i,w,0))
 if s:
  for i in range(k,a):
   for u in range(m):desc.append((2,0,i,0,0,0,u))
   if t and cp==0:
    for w in range(1,a):desc.append((3,0,i,0,0,w,0))
 assert len(desc)==rec['rows'] and all(0<=i<len(desc) for i in old[1:])
 sel=[desc[i] for i in old[1:]];assert len(sel)==H
 V=np.zeros((N,H),np.int64);W=np.zeros((a*m,H),np.int64)
 for z,(kind,l,i,j,owner,ra,rb) in enumerate(sel):
  if kind<2:V[l,z]=1
  else:V[:,z]=X[:,i]*Y[:,j]
  if kind==0:W[rb::m,z]=X[l]
  elif kind==1:W[ra*m:(ra+1)*m,z]=Y[l]
  else:W[ra*m+rb,z]=1
 JV=J@V%P;FW=F@W%P;M=((JV).T[:,:,None]*(FW).T[:,None,:]).reshape(H,H)%P
 Minv=inverse(M)
 # Check exact data identities; no mathematical claim until the Lean proof.
 assert np.array_equal(A0[pA,:]@invA%P,np.eye(len(pA),dtype=np.int64))
 assert np.array_equal(C.T[pB,:]@invB%P,np.eye(len(pB),dtype=np.int64))
 assert np.array_equal(M@Minv%P,np.eye(H,dtype=np.int64))
 arr=dict(X=X,Y=Y,RX=RX,RY=RY,A=A0,B=C,J=J,F=F,pA=np.array(pA),fA=np.array(fA),pB=np.array(pB),fB=np.array(fB),invA=invA,invB=invB,V=V,W=W,JV=JV,FW=FW,M=M,Minv=Minv)
 assert all(x.dtype.kind in 'iu' for x in arr.values())
 OUT.mkdir(exist_ok=True);name=OUT/f'key{idx:02d}.npz';meta=OUT/f'key{idx:02d}.json';assert not name.exists() and not meta.exists()
 with name.open('xb') as f:np.savez_compressed(f,**{k:np.asarray(v,dtype='<i8') for k,v in arr.items()})
 payload={'status':'fixed original raw certificate; NOT Lean proof','index':idx,'shape':rec['p'],'seed':seed,'original_csv':lines[idx],'original_pivot_line':piv[idx],'selected_labels':sel,'raw_source_sha256':expected,'npz_sha256':sha(name),'array_sha256':{k:hashlib.sha256(np.asarray(v,dtype='<i8').tobytes()).hexdigest() for k,v in arr.items()},'array_shapes':{k:list(v.shape) for k,v in arr.items()}}
 with meta.open('x') as f:json.dump(payload,f,indent=2);f.write('\n')
 print(idx,name.stat().st_size,sha(name),sha(meta))
if __name__=='__main__':
 assert len(sys.argv)==2
 run(int(sys.argv[1]))
