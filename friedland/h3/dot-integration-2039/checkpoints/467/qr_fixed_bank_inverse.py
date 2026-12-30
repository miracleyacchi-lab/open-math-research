#!/usr/bin/env python3
"""Materialize a FIXED prior Q bank row for packed Lean certificate.
No seed/pivot search over candidate rows; use original saved seed and
selected physical row indices. Compute only the chart pivots and right
inverse necessary to certify that already selected minor.
"""
import sys,json,hashlib
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
OUT=ROOT/'qr-certs'
P=1009
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def echelon(A):
 A=np.array(A,dtype=np.int64,copy=True)%P
 rows,cols=A.shape;ids=list(range(rows));pv=[];used=[];h=0
 for j in range(cols):
  nz=np.flatnonzero(A[h:,j]); 
  if not len(nz):continue
  i=h+int(nz[0]);A[[h,i]]=A[[i,h]];ids[h],ids[i]=ids[i],ids[h];pv.append(j);used.append(ids[h])
  A[h,j:]=A[h,j:]*pow(int(A[h,j]),-1,P)%P
  if h+1<rows:A[h+1:,j:]=(A[h+1:,j:]-A[h+1:,j,None]*A[h,j:][None,:])%P
  h+=1
  if h==rows:break
 return A,pv,used
def kernel(A,expected):
 W,pv,used=echelon(A);n=A.shape[1]
 free=[j for j in range(n) if j not in pv]
 assert len(free)==expected
 B=np.zeros((len(free),n),dtype=np.int64)
 for i,j in enumerate(free):
  B[i,j]=1
  for z in range(len(pv)-1,-1,-1):
   c=pv[z];B[i,c]=-(W[z,c+1:]@B[i,c+1:])%P
 assert not np.any(B@A.T%P)
 assert np.array_equal(B[:,free],np.eye(len(free),dtype=np.int64))
 return B,pv,used
def inverse(A):
 A=np.asarray(A,dtype=np.int64)%P
 n=A.shape[0];assert A.shape==(n,n)
 W=np.concatenate([A,np.eye(n,dtype=np.int64)],axis=1)
 for j in range(n):
  nz=np.flatnonzero(W[j:,j]);assert len(nz),'fixed original pivot square not invertible'
  i=j+int(nz[0]);W[[i,j]]=W[[j,i]]
  W[j,j:]=W[j,j:]*pow(int(W[j,j]),-1,P)%P
  old=W[:,j].copy();old[j]=0
  W[:,j:]=(W[:,j:]-old[:,None]*W[j,j:][None,:])%P
 C=W[:,n:]; assert np.array_equal(W[:,:n],np.eye(n,dtype=np.int64))
 assert np.array_equal(A@C%P,np.eye(n,dtype=np.int64))
 return C
def actual_block(a,n,H,s,z):
 xs=[];ys=[]
 for _ in range(a*n-H-s):
  x=[];y=[]
  for i in range(a):z=z*48271%2147483647;x.append(z%P)
  for j in range(n):z=z*48271%2147483647;y.append(z%P)
  xs.append(x);ys.append(y)
 return np.array(xs,dtype=np.int64).reshape(-1,a),np.array(ys,dtype=np.int64).reshape(-1,n),z
def run(rec):
 a,k,n,H,s,m,G,t,same=rec['p'];z=rec['seed'];idx=rec['index'];d=rec['dprime'];L=rec['columns'];assert d*G==L
 X,Y,z=actual_block(a,n,H,s,z)
 if same:RX,RY=X.copy(),Y.copy()
 else:RX,RY,z=actual_block(a,m,G,t,z)
 N=len(X);R=len(RX);A=(X[:,:,None]*Y[:,None,:]).reshape(N,a*n);B0=(RX[:,:,None]*RY[:,None,:]).reshape(R,a*m)
 As=A.copy();C=B0.copy()
 if s:
  v=np.zeros((1,a*n),np.int64);v[0,0]=1;As=np.vstack([As,v])
 cp=0 if same else 1
 if t:
  v=np.zeros((1,a*m),np.int64);v[0,cp*m]=1;C=np.vstack([C,v])
 _,pS,_=kernel(As,H);F,pB,_=kernel(C,G)
 fidx=[i*n+j for i in range(k,a) for j in range(s,n)];A0=A[:,fidx]
 J,pA,_=kernel(A0.T,d)
 invA0=inverse(A0[pA,:]);invB=inverse(C[:,pB]);invAs=inverse(As[:,pS])
 desc=[]
 for l in range(N):
  for u in range(m):desc.append((0,l,0,0,0,0,u))
  if same:
   for w in range(a):desc.append((1,l,0,0,0,w,0))
 for i in range(a):
  for j in range(n):
   v=i if i<k and j>=s else 0 if s and i>=k and j==0 else None
   if v is None:continue
   for u in range(m):desc.append((2,0,i,j,v,v,u))
   if t and v==cp:
    for w in range(a):
     if w!=v:desc.append((3,0,i,j,v,w,0))
 assert len(desc)==rec['rows']
 sel=[desc[i] for i in rec['selectedPhysicalRows']]
 assert len(sel)==L
 V=np.zeros((N,L),np.int64);W=np.zeros((a*m,L),np.int64)
 for z,(kind,l,i,j,v,ra,rb) in enumerate(sel):
  if kind<2:V[l,z]=1
  else:V[:,z]=X[:,i]*Y[:,j]
  if kind==0:W[rb::m,z]=X[l]
  elif kind==1:W[ra*m:(ra+1)*m,z]=Y[l]
  else:W[ra*m+rb,z]=1
 M0=((J@V%P).T[:,:,None]*(F@W%P).T[:,None,:]).reshape(L,L)%P
 Minv=inverse(M0)
 meta={'a':a,'kmark':k,'sender':[n,H,s],'receiver':[m,G,t],'same':bool(same),'seed':rec['seed'],'index':idx,
       'coordinate_free':False,'sender_radial_rows':len(As),'sender_radial_pivots':pS,'receiver_radial_rows':len(C),'receiver_radial_pivots':pB,'free_columns':len(fidx),'free_pivot_rows':pA,'free_pivot_columns':list(range(len(fidx))),'d':d,'rows':len(desc),'columns':L,'rank':L,'rank_selected_rows':rec['selectedPhysicalRows']}
 arrays={'xs':X,'ys':Y,'xr':RX,'yr':RY,'J':J,'F':F,'invA0':invA0,'invB':invB,'invAs':invAs,'M0':M0,'Minv':Minv}
 # Original fixed raw seed and selected row ids are included, no new search.
 npz=OUT/f'QRBankFixed{idx}.npz';js=OUT/f'QRBankFixed{idx}.json'
 np.savez_compressed(npz,**{f'{idx:02d}_{key}':v.astype(np.int16) for key,v in arrays.items()})
 meta['npz_sha256']=sha(npz);meta['source_ledger_sha256']=sha(ROOT/'FA-QR-bank-original-full.json')
 js.write_text(json.dumps(meta,separators=(',',':'))+'\n')
 print(idx,'k',k,'selected_dim',L,'npz',sha(npz),'ledger',sha(js))
if __name__=='__main__':
 data=[]
 for name in ['FA-QR-bank-original-full.json','FA-QR-bank-original-special.json']:
  data+=json.loads((ROOT/name).read_text())
 lookup={r['index']:r for r in data}
 for idx in map(int,sys.argv[1:]):
  if idx not in lookup:raise SystemExit('not an original selected key')
  run(lookup[idx])
