from pathlib import Path as P
import io,json,hashlib,tarfile,os
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
g=p/'git-696-exact-receiver-quotient-three-same-slot63-source';g.mkdir(exist_ok=True)
dat={}
for gl in ['U2AllSixOriginalPostquotientEdges*ConcreteIndexR3.lean','U2TheOriginalThreeTrueFourBySeventyFour*Dec27.lean','U2AnySevenBy74GenuineRawCertificateOnFourteenBy55NeedsAtLeast696*Dec27.lean']:
 f=next(x for x in q.glob(gl)if '.audit' not in x.name);dat['source/'+f.name]=f.read_bytes()
for n in [P(__file__).name,'schedule-literal-six-edge-index-specialization-after-current-622-ticket-without-a-second-live-lean-check.py','derive-the-four-actual-before-quotient-native-vectors-and-physically-consume-the-six-receiver-projections.py']:dat['generators/'+n]=(d/n).read_bytes()
f=next(x for x in (p/'future-ordinary-units').glob('U2AllSixOriginalPost*ExactFinCastR2')if x.is_dir())
for n in ['strict.log','strict.time']:dat['earlier-diagnostic/'+n]=(f/n).read_bytes()
dat['manifest.json']=json.dumps({'scope':'Working change only. 3 native 4x74 actual receiver quotients and 4 native 74x3 matrices. All 3 last 74x3 matrices are byte equal before their three DIFFERENT quotient maps, from actual slot63/first seven-dimensional slot of sender6, G==1. Six exact quotient equalities, a generic arbitrary-field rank rigidity condition, and an index-specialized reworking of the previous typeclass diagnostic are being tested; numerical validation alone never closes a mathematical port.','nativeInput':'25dc9443f29fcc5004ffafc303039243d947d277ac0db23e6bf294b5ac055b39','original180Index':'b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d','acceptedGenuineRawInputs':'a2b4ece020372984fe0a609302c16fa05143ffaf0c7000d3ecc9339adf23e969'},indent=2,ensure_ascii=False).encode()
dat['SHA256SUMS']=''.join(h(v)+'  '+n+'\n'for n,v in sorted(dat.items())).encode()
out=p/'H3-U2-True-Sparse-696-Three-Original-Quotients-Four-Physical-Images-And-One-Slot63-Working-Revision-After-K-Verified-F766-Dec27.tar.xz'
if not out.exists():
 with tarfile.open(out,'x:xz')as tf:
  for n,v in sorted(dat.items()):
   e=tarfile.TarInfo(n);e.size=len(v);tf.addfile(e,io.BytesIO(v))
with tarfile.open(out)as tf:assert all(tf.extractfile(n).read()==v for n,v in dat.items())
for n,v in dat.items():
 f=g/n;f.parent.mkdir(exist_ok=True,parents=True)
 if not f.is_file():f.write_bytes(v)
 else:assert f.read_bytes()==v
if not (g/out.name).exists():os.link(out,g/out.name)
print(out.name,out.stat().st_size,len(dat),h(out.read_bytes()))
