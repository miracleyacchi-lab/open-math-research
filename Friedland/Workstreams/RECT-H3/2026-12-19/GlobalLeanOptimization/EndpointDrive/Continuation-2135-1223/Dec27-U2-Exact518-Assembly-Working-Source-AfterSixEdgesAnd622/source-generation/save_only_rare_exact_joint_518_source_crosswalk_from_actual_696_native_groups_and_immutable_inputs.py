from pathlib import Path as P
import json,io,tarfile,hashlib,os
d=P(__file__).resolve().parent;p=d.parent;s=p/'selected';sha=lambda b:hashlib.sha256(b).hexdigest()
data={}
for gl in ['U2TheSevenActualMixedFloorRowsAtThe696*Dec27.lean','U2TheActualOriginal518By518JointGaleImplication*Dec27.lean','U2ExactlyTheTrueSeventyFourPhysicalOwnerForwards*Dec27.lean']:
 f=next(x for x in s.glob(gl)if '.audit'not in x.name);data['source/'+f.name]=f.read_bytes()
data['source-generation/'+P(__file__).name]=P(__file__).read_bytes()
data['original-dependencies.json']=json.dumps({'status':'UNACCEPTED assembly sources only. 74 owner forward kernels, four actual three-dimensional sender coordinates from (04), and 3 native receiver 70-column left inverses and 4 quotient kills from (05/06) are the remaining matrices in this assembly. The full 518 and the native raw-to-Grid result do NOT follow from separate numeric reports.','six-accepted':'9587e35f5de4a7ebb2f00dac41babea3c415dc85fb70a7bc7983775b653a3df9','tail-accepted':'5f50f103ea227675f2798194aa7c0cb679cf98a9ae08f0ebe3548eb8381ec9e6','true-selected-696-raw-input':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39','shared74-one-receiver-source':'c8e7c8969ad179db6bf6c1201d1512268433f9a5cd4791dd9303728ac5c276b3','physical-before-projections-source':'5959422df57fb8ebc705bc0726c339164f853a2e6bdd6ea5c111fe3507f7ab70','numeric-receipts':'b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d','native-622-and-exact-input-source':'c4b889c3032eee532b81ebf4ae19035c29ca0c1d7f83d8ab7c429b93ffc461d5'},indent=2).encode()
data['SHA256SUMS']=''.join(sha(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode()
n='H3-U2-Working-Exact-Original-518-Assembly-From-Four-Actual-Senders-Three-Actual-Receivers-and-SeventyFour-Own-Physical-Polar-Charts-Not-Full-K-Dec27.tar.xz';f=p/n
if not f.exists():
 with tarfile.open(f,'x:xz')as tf:
  for k,v in sorted(data.items()):
   t=tarfile.TarInfo(k);t.size=len(v);tf.addfile(t,io.BytesIO(v))
with tarfile.open(f)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
g=p/'git-native696-actual-joint-518-bridge-working-source-only';g.mkdir(exist_ok=True)
for k,v in data.items():
 o=g/k;o.parent.mkdir(exist_ok=True,parents=True)
 if not o.exists():o.write_bytes(v)
 else:assert o.read_bytes()==v
if not (g/n).exists():os.link(f,g/n)
print(n,f.stat().st_size,len(data),sha(f.read_bytes()))
