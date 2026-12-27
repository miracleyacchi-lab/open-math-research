from pathlib import Path as P
import numpy as np,json,hashlib,tarfile,io,os
d=P(__file__).parent;p=d.parent;h=lambda b:hashlib.sha256(b).hexdigest();o=d/'another-genuine-696-one-local-chart-with-660-physical-unit-marks-and-two-spoke-columns';o.mkdir(exist_ok=True);rng=np.random.default_rng(202612271856);p0=1009
def rref(A):
 A=A.copy()%p0;m,n=A.shape;i=0;pv=[]
 for j in range(n):
  inds=np.flatnonzero(A[i:,j])
  if not len(inds):continue
  s=i+inds[0];A[[i,s]]=A[[s,i]];A[i]=A[i]*pow(int(A[i,j]),-1,p0)%p0;c=A[:,j].copy();c[i]=0;A=(A-c[:,None]*A[i])%p0;pv.append(j);i+=1
  if i==m:break
 return A,pv
def kerd(A):
 a,pv=rref(A);n=A.shape[1];fr=[i for i in range(n)if i not in pv];q=np.zeros((n,len(fr)),dtype=np.int64);q[fr]=np.eye(len(fr),dtype=np.int64);q[pv]=-a[:len(pv),fr]%p0
 assert not np.any(A@q%p0);return q,pv,fr
def stash(n,arr):
 f=o/(n+'.npy')
 if f.exists():assert np.array_equal(np.load(f),arr)
 else:np.save(f,np.asarray(arr,dtype=np.uint16))
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
groups=np.arange(55)%13;X=rng.integers(1,p0,(36,13));Y=rng.integers(1,p0,(36,55));g=np.concatenate([Y,Y*X[:,groups]%p0],axis=1);G,gp,gf=kerd(g)
assert len(gp)==36 and len(gf)==74;stash('unscaled36original-x-last13-hub-is-one',X);stash('unscaled36original-y55',Y);stash('each-physical-column-leaf-label-zero-based',groups);stash('free-global74-after-36-rows',gf)
planes=[];own=[]
for i in range(21):
 C=(X[:,groups]-X[i,groups])*Y%p0;Group=(np.arange(13)[:,None]==groups[None,:])*Y[i]%p0
 B=np.vstack([np.delete(C,i,axis=0),Group]);K,pc,fc=kerd(B);assert K.shape==(55,7)and len(pc)==48
 M=np.concatenate([-X[i,groups,None]*K%p0,K]);assert not np.any(g@M%p0)
 planes.append(M[gf]);own.append({'owner':i,'pivotColumns':pc,'freeColumns':fc})
 stash('compressed-owner-%02d-seven-real-column-basis'%i,K)
rec=np.concatenate(planes[:10],axis=1);Q,rp,rf=kerd(rec.T);Q=Q.T;assert Q.shape==(4,74);stash('real-four-quotient-of-first-ten-receiver-labels',Q)
send=np.concatenate(planes[10:],axis=1);Z,sp,sf=kerd(send);assert Z.shape==(77,3);stash('real-sender-three-for-eleven-literal-owners',Z)
F=np.stack([Q@v@Z[7*i:7*i+7]%p0 for i,v in enumerate(planes[10:])]).reshape(11,12);f,fp,ff=kerd(F);assert len(fp)==10 and ff==[10,11];K=f.reshape(4,3,2);idx=[(0,1),(0,2),(1,2)];T=[]
for c,e in idx:T.append([(K[0,c,i]*K[1,e,j]-K[0,e,i]*K[1,c,j]+(i!=j)*(K[0,c,j]*K[1,e,i]-K[0,e,j]*K[1,c,i]))%p0 for i,j in [(0,0),(0,1),(1,1)]])
T=np.array(T);assert len(rref(T)[1])==3;det=int(T[0,0]*(T[1,1]*T[2,2]-T[1,2]*T[2,1])-T[0,1]*(T[1,0]*T[2,2]-T[1,2]*T[2,0])+T[0,2]*(T[1,0]*T[2,1]-T[1,1]*T[2,0]))%p0;assert det
stash('honest-eleven-owner-bilinear-table',F);stash('honest-two-free-directions',f);stash('three-small-original-owner-quadric-coefficients',T)
z=(([(j,i)for j in range(55)for i in range(14) if i not in (0,int(groups[j])+1)]))
assert len(set(z))==660
# The original mark list is EXACT: first the 36 explicit dense decomposable
# pairs, then the 660 unit pairs in dictionary order of the inactive cells.
stash('all-660-true-original-unit-cell-marks',z)
entry={'field':1009,'seed':202612271856,'dense-plus-unit-original-rank-list':[36,660,696],'shape':[14,55,630],'true-E':74,'original-rows':{'global':[36,110,36],'owned':['35 other original mark constraints plus 13 original label budgets',48,55,48],'receiver':[74,70,70],'sender':[74,77,74],'F':[11,12,10],'threeQuadrics':[3,3,3],'det3':det},'physical-interpretation':'Each b-column j leaves two physical coefficients F[j,0], F[j,1+(j mod 13)]. Other 660 unit marks zero all others. At dense sender t, x_t[0]=1, so F[j,0]=-x_t[1+g_j]h_j and F[j,1+g_j]=h_j. Genuine remaining equations are 13 grouped y_t sums plus 35 different global mark differences. Only one genuine local ordered 11+10 owner orbit is used; the same original full rank list is fixed for everyone.','true-owner-chart-pivots':own,'global-pivot-columns':gp,'receiver-quotient-pivot-columns-on-transpose':rp,'sender-pivot-columns':sp,'flat-pivot-columns':fp,'status':'separate new structured marks, not interchangeable with old 622/74 arrays. Numerics prior to Lean proof for these actual shapes. No cut or full U2.'}
put(o/'manifest.json',(json.dumps(entry,indent=2)+'\n').encode());files={'raw/'+f.name:f.read_bytes()for f in sorted(o.iterdir())if f.is_file()};files.update({'generator.py':P(__file__).read_bytes(),'README.txt':b'The number of original bilinear evaluations is still r=696. New fallback is relevant to arbitrary two-spoke masks, not a second validation of the old 74 dense / 622 singleton example. Exact row reduction uses 21 local owners out of 36 dense marks, single nonzero chart, three projective quadrics. Raw finite arrays and fixed ordered owner label roles are supplied without claiming characteristic-zero or any kernel result.\n'});files['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(files.items())).encode();a=p/'H3-U2-A-New-Two-Spoke-Physical-Chart-At-One-Genuine-Sender-And-Receiver-Of-696-With-660-Actual-Unit-Original-Marks-And-21-Small48By55-Owner-Charts-PreLean-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(files.items()):t=tarfile.TarInfo(k);t.size=len(v);tf.addfile(t,io.BytesIO(v))
go=p/'git-u2-physical-two-spoke-native-mark-660-and-one-open-projective-candidate';go.mkdir(exist_ok=True)
for k,v in files.items():f0=go/k;f0.parent.mkdir(exist_ok=True,parents=True);put(f0,v)
os.link(a,go/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in files.items())
print(a.name,len(files),a.stat().st_size,h(a.read_bytes()),int(det),T.tolist())
