from pathlib import Path as P
import hashlib,json,numpy as np,itertools,tarfile,io,os
d=P(__file__).resolve().parent;p0=d.parent;w=d/'candidate-202612270120';raw=d/'all-four-real-physical-source-level-certificates';out=d/'true-6117-projective-whole-four-senders-by-three-receivers-physical-witnesses';out.mkdir(exist_ok=True);h=lambda b:hashlib.sha256(b).hexdigest(); prime=1009
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
def rrf(a):
 a=a.copy()%prime;m,n=a.shape;u=np.eye(m,dtype=np.int64);r=0;pi=[]
 for j in range(n):
  ci=np.nonzero(a[r:,j])[0]
  if not len(ci):continue
  s=r+ci[0];a[[s,r]]=a[[r,s]];u[[s,r]]=u[[r,s]]
  b=pow(int(a[r,j]),-1,prime);a[r]=b*a[r]%prime;u[r]=b*u[r]%prime
  c=a[:,j].copy();c[r]=0;a=(a-c[:,None]*a[r])%prime;u=(u-c[:,None]*u[r])%prime;pi.append(j);r+=1
  if r==m:break
 return a,pi,u
src={};files={}
for f in [w/'planes.npy',*[w/('senderZ%d.npy'%z)for z in [1,3,5,6]],*[raw/('05-original-receiver-four-annihilating-quotients-%d.npz'%z)for z in [0,2,4]]]: src[f.name]=h(f.read_bytes());files['input/'+f.name]=f.read_bytes()
planes=np.load(w/'planes.npy').astype('int64');idx=[]
pairs=list(itertools.combinations(range(4),2));pairz=list(itertools.combinations(range(3),2))
for sender,begin in zip([1,3,5,6],[10,31,52,63]):
 Z=np.load(w/('senderZ%d.npy'%sender)).astype('int64').reshape(11,7,3)
 for receiver in (0,2,4):
  Q=np.load(raw/('05-original-receiver-four-annihilating-quotients-%d.npz'%receiver))['left'].astype('int64')
  mats=np.stack([Q@planes[begin+i]@Z[i]%prime for i in range(11)]);F=mats.reshape(11,12);ga,piv,tr=rrf(F);assert len(piv)==10 and not np.any(F.sum(axis=0)%prime)
  free=[i for i in range(12)if i not in piv];ker=np.zeros((12,2),dtype=np.int64);ker[free]=np.eye(2,dtype='int64');ker[piv]=(-ga[:10,free])%prime;left=np.zeros((12,11),dtype=np.int64);left[piv,:]=tr[:10,:]
  assert np.array_equal((left@F+ker@np.eye(12,dtype='int64')[free,:])%prime,np.eye(12,dtype='int64'))
  K=ker.reshape(4,3,2);mw=[];i4=[]
  for a,b in pairs:
   for c,e in pairz:
    i4.append([a,b,c,e]);mw.append([(K[a,c,i]*K[b,e,j]-K[a,e,i]*K[b,c,j]+(i!=j)*(K[a,c,j]*K[b,e,i]-K[a,e,j]*K[b,c,i]))%prime for i,j in [(0,0),(0,1),(1,1)]])
  mw=np.array(mw);_,sel,_=rrf(mw.T);assert len(sel)==3;D=mw[sel];I,_,leftD=rrf(D);assert np.array_equal(I,np.eye(3,dtype='int64'))and np.array_equal(leftD@D%prime,I)
  det=int(D[0,0]*(D[1,1]*D[2,2]-D[1,2]*D[2,1])-D[0,1]*(D[1,0]*D[2,2]-D[1,2]*D[2,0])+D[0,2]*(D[1,0]*D[2,1]-D[1,1]*D[2,0]))%prime;assert det
  obj={'sender':sender,'receiver':receiver,'sender-start-owner':begin,'physical-twelve-inputs-original-path':'Q[receiver] @ planes[begin+i] @ senderZ[sender][7i:7i+7,:], 0<=i<11','F11x12':F.tolist(),'free-flat-slots':free,'two-kernel-matrices-columns-12x2':ker.tolist(),'left-coordinate-reduction12x11':left.tolist(),'minor-rows-0,1-and-columns-2,3':[i4[z]for z in sel],'squared-cross-squared-three-rows':D.tolist(),'left-three-quadrics':leftD.tolist(),'det3':det,'field-modulus':prime}
  f='source-pair-%d-%d.json'%(sender,receiver);b=(json.dumps(obj,separators=(',',':'))+'\n').encode();put(out/f,b);files['pair/'+f]=b;idx.append({'sender':sender,'receiver':receiver,'rank-F':10,'rank-of-three-Veronese-rows':3,'det3':det,'SHA256':h(b)})
entry={'prime':1009,'description':'Original actual 696 table, all four real senders, all three real receivers. The zero sum of the eleven blocks is verified separately from ten independent rows. At each same pair a literal 12x11 left certificate reduces all bilinear tensors in the kernel to two coordinates; three 2x2 minors offer an invertible quadratic Veronese table. This is algebraic, not merely absence of F1009-valued solutions. Actual Lean, lift of physical rational matrices, and H3 exact not yet claimed. Historical owner, sender & quotient pivot validation is reused rather than rerun. No official cut; #133 genuine positive example only.','original-domain-and-roster':[14,55,630,696],'input-SHA256':src,'pairs':idx};b=(json.dumps(entry,indent=2)+'\n').encode();put(out/'manifest.json',b);files['manifest.json']=b;files['generate.py']=P(__file__).read_bytes()
files['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(files.items())).encode();a=p0/'H3-U2-True-Original-6117-Postmarked-Four-By-Three-Real-Pairs-at-696-All-Twelve-Physical-Flattenings-and-Three-Quadrics-Each-PreLean-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(files.items()):z=tarfile.TarInfo(k);z.size=len(v);tf.addfile(z,io.BytesIO(v))
g=p0/'git-u2-true-6117-twelve-pairs-696-source-and-witnesses';g.mkdir(exist_ok=True)
for k,v in files.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in files.items())
print(a.name,len(files),a.stat().st_size,h(a.read_bytes()),[v['det3']for v in idx])
