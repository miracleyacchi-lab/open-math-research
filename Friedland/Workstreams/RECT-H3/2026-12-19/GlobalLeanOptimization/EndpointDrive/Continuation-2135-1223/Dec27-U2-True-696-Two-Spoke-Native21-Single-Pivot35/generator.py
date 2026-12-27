from pathlib import Path as P
import json,hashlib,fcntl,tarfile,io,os
import numpy as np
D=P(__file__).parent;p=D.parent;q=p/'selected';orig=D/'another-genuine-696-one-local-chart-with-660-physical-unit-marks-and-two-spoke-columns'
h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,v):
 f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():assert f.read_bytes()==v,(f,'existing')
 else:f.write_bytes(v)
def src(pattern):return next(f for f in q.glob(pattern) if not f.name.endswith('.audit.lean'))
old=src('U2InEveryOriginalTwoSpoke*OriginalRankR2.lean');old2=src('U2EachOriginalDenseOwner*OriginalRankR2.lean')
new=old.stem+'StrictSeqR3';new2=old2.stem+'StrictSeqR3'
s=old.read_text();assert s.count('<;> ring')==2
put(q/(new+'.lean'),s.replace(' <;> ring','; ring').encode());put(q/(new2+'.lean'),old2.read_text().replace('import '+old.stem,'import '+new).encode())
anchor=src('U2EveryGenuineTwoSpokeOriginalOwnerEliminates*.lean')
X=np.load(orig/'unscaled36original-x-last13-hub-is-one.npy');Y=np.load(orig/'unscaled36original-y55.npy');g=np.load(orig/'each-physical-column-leaf-label-zero-based.npy');pr=1009;X=X.astype(int);Y=Y.astype(int);g=g.astype(int)
assert X.shape==(36,13) and Y.shape==(36,55) and (g==np.arange(55)%13).all()
def npb(v):
 f=io.BytesIO();np.save(f,v);return f.getvalue()
def modinv(A):
 A=np.array(A)%pr;N=len(A);T=np.column_stack([A,np.eye(N,dtype='int64')]);det=1
 for j in range(N):
  v=next(i for i in range(j,N) if T[i,j]%pr)
  if v!=j:T[[j,v]]=T[[v,j]];det=-det
  k=int(T[j,j]);det=det*k%pr;T[j]=T[j]*pow(k,-1,pr)%pr
  for i in range(N):
   if i!=j:T[i]=(T[i]-T[i,j]*T[j])%pr
 I=T[:,N:];assert (I@A%pr==np.eye(N,dtype=int)).all()
 return I,det
dat={};rows=[];bfix=np.arange(13,55);leaves=g[bfix]
for t in range(21):
 O=np.load(orig/('compressed-owner-%02d-seven-real-column-basis.npy'%t));assert O.shape==(55,7);O=O.astype(int)
 assert (O[48:]==np.eye(7,dtype=int)).all()
 other=np.delete(np.arange(36),t)
 rev=np.array([pow(int(y),-1,pr)for y in Y[t]])
 rat=Y[other]*rev%pr
 M=(X[other][:,leaves]-X[t,leaves])*(rat[:,bfix]-rat[:,leaves])%pr
 Z=Y[t,bfix,None]*O[bfix]%pr
 assert not np.any(M@Z%pr) and (Z[35:]==np.diag(Y[t,48:])).all()
 inv,det=modinv(M[:,:35]);assert np.all((-inv@M[:,35:]@Z[35:])%pr==Z[:35])
 dat['owner/%02d-inverse-of-the-true-35-original-rows.npy'%t]=npb(inv.astype('uint16'))
 rows.append({'owner':t,'nonowner_rows':list(map(int,other)),'det35':int(det),'witness-free-scale':list(map(int,Y[t,48:])),'regenerated35x42_sha256':h(npb(M.astype('uint16'))),'original7basis_sha256':h((orig/('compressed-owner-%02d-seven-real-column-basis.npy'%t)).read_bytes())})
pins={f.name:h(f.read_bytes()) for f in orig.glob('*.npy')}
dat.update({'same-21-physical-owners.json':json.dumps({'sourceArchive':'459a0bc3d614c12106bc0e4439fd68069c6e8fb0b93752eda95ccddb097526d5','marks':pins,'all21':rows,'counted_as_lean':False},indent=2).encode(),'generator.py':P(__file__).read_bytes(),'README.txt':b'Original 14 x 55 x 630, r696. At each of the 21 fixed dense marks eliminate 13 genuine original anchor columns via the actual y of the same mark. All 21 35x42 matrices on the remaining 42 columns have the SAME first 35 pivot column indices, using the original 7 coordinates scaled by physical Y_t. No new unknown chart or alternate coordinates for sender/receiver. A numerical certificate, not a Lean acceptance or a complex GridSpan. Left inverses and actual inputs included or immutably pinned.\n'})
for f in [q/(new+'.lean'),q/(new2+'.lean'),anchor]:dat['source/'+f.name]=f.read_bytes()
dat['SHA256SUMS']=''.join(h(v)+'  '+k+'\n' for k,v in sorted(dat.items())).encode()
A=p/'H3-U2-All-Twenty-One-Actual-Owners-At-The-Same-Original-696-Chart-On-35-By-42-Y-Ratio-Differences-With-One-Common-Pivot-Set-and-Clean-Original-Proof-Sources-PreLean-Dec27.tar.xz'
if not A.exists():
 with tarfile.open(A,'x:xz')as tf:
  for k,v in sorted(dat.items()):info=tarfile.TarInfo(k);info.size=len(v);tf.addfile(info,io.BytesIO(v))
git=p/'git-u2-all-twenty-one-real-beforechosen-696-35-by-42-on-same-mark'
for k,v in dat.items():put(git/k,v)
if not (git/A.name).exists():os.link(A,git/A.name)
with tarfile.open(A)as tf:assert all(tf.extractfile(k).read()==v for k,v in dat.items())
Q=D/'original696-one-lane-heavy-queue.json'
with(D/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=Q.read_bytes();oq=json.loads(raw);ns={x['name']for x in oq};put(D/'immutable-queue-snapshots'/(h(raw)+'.json'),raw)
 for nm,prio,req in [(new,9.904,[]),(new2,9.905,[new]),(anchor.stem,9.906,[])]:
  if nm not in ns:oq.append({'name':nm,'priority':prio,'requires':req,'action':'warm'})
 tmp=Q.with_suffix('.actual-21-small-pivots');tmp.write_text(json.dumps(oq,indent=2)+'\n');tmp.replace(Q)
print(A.name,A.stat().st_size,len(dat),h(A.read_bytes()),[x['det35']for x in rows])
