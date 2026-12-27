from pathlib import Path as P
import json,hashlib,tarfile,io,os
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';dat={}
for gl in ['U2*Exact770R3.lean','U2AnyOriginalRawGaleBankCanAddAnEntire*Dec27.lean','U2TheGenuineSingleMarkedFloorSurvivesBoth*Dec27.lean']:
 for f in q.glob(gl):
  if '.audit.' not in f.name:dat['source/'+f.name]=f.read_bytes()
assert len(dat)==6
for n in [P(__file__).name,'single-durable-priority-queue-for-the-actual-six-696-edges-and-622-physical-marks.py','derive_the_two_axis_original_696_padded_band_without_brute_scanning_third_widths.py','true_native_axis_padding_63_boxes_254_conditional_widths.json','original696-one-lane-heavy-queue.json']:dat['reproduce/'+n]=(d/n).read_bytes()
f=next(x for x in (p/'future-ordinary-units').glob('U2The622ActualTailPairs*ExactFinCastR2')if x.is_dir())
for n in ['strict.log','strict.time']:dat['previous-diagnostic/'+n]=(f/n).read_bytes()
dat['status.json']=json.dumps({'accepted':False,'reference':'Only earlier original inputs f766, ordinary/K positive. This source for native axis transport and corrected 622 index not entitled to advance root, cuts, or global closure.','officialParent':'4ddee455','acceptedSparseInputArchive':'a2b4ece020372984fe0a609302c16fa05143ffaf0c7000d3ecc9339adf23e969','physicalReceiptsIndex':'b626d9d0c1750fa1e19b58700a538aa46e85af7bde492a1bf09cf9c37030c21d','olderSixExplicitAndProjectedFour':'5959422df57fb8ebc705bc0726c339164f853a2e6bdd6ea5c111fe3507f7ab70'},indent=2).encode()
h=lambda b:hashlib.sha256(b).hexdigest()
dat['SHA256SUMS']=''.join(h(v)+'  '+n+'\n'for n,v in sorted(dat.items())).encode()
out=p/'H3-U2-Original-Physical-622-R3-and-Two-Axis-Same-Floor-Minus-Two-Pivots-Source-Only-63-Pairs-254-Conditional-Widths-Dec27.tar.xz'
if not out.exists():
 with tarfile.open(out,'x:xz')as tf:
  for n,v in sorted(dat.items()):
   e=tarfile.TarInfo(n);e.size=len(v);tf.addfile(e,io.BytesIO(v))
with tarfile.open(out)as tf:assert all(tf.extractfile(n).read()==v for n,v in dat.items())
g=p/'git-native-622-input-r3-before-696-K-double-axis-unchanged-owners';g.mkdir(exist_ok=True)
for n,v in dat.items():
 f=g/n;f.parent.mkdir(exist_ok=True,parents=True)
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
if not (g/out.name).exists():os.link(out,g/out.name)
print(out.name,out.stat().st_size,len(dat),h(out.read_bytes()))
