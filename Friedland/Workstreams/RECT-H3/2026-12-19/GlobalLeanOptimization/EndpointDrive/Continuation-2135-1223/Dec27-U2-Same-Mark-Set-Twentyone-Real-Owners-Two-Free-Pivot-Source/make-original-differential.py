from pathlib import Path as P
import json,hashlib,tarfile,io,os
d=P(__file__).parent;p=d.parent;q=p/'selected';h=lambda x:hashlib.sha256(x).hexdigest()
def put(f,v):
 f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
files={'make-original-differential.py':P(__file__).read_bytes(),'README.txt':b'True original 696 work in progress, not a cut. Paired ring of actual rational good-reduction marks, exact units and matrix inverses/column solutions, genuine tensor product two-free chart and finite three-quadrics imply all characteristic-zero directions, with the literal dense-unit original roster. Accepted parent and numerical input pins included. Do not count warm/cold unsatisfied obligations as accepted.\n'}
for sc in ['U2EveryCertifiedFinitePivotLeftInverseOnOne*Dec27.lean','U2TheThreeTrueBeforemarkedReceiverSender*Dec27.lean','U2SelectingOnlyTheTrueOriginalPhysicalRowPivot*Dec27.lean','U2TheEntireConcrete696OriginalPhysicalRoster*Dec27.lean','U2TheIntegerPolynomialRowOfEveryOne*Dec27.lean','U2AnEntireFixedOriginalIntegerMarkedProjectionCircuit*MapMatrixR2.lean']:
 f=next(f for f in q.glob(sc) if '.audit.'not in f.name); files['source/'+f.name]=f.read_bytes()
record={'lean':'4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','preliminary_original_input_archives':['459a0bc3d614c12106bc0e4439fd68069c6e8fb0b93752eda95ccddb097526d5','4f6915a60b1a2ffc2d1d5527d78d6db48e8a66016572d90fca8f651f8d36e1ec','c976f4414fdf05b37c628097602962f49f45a5f4783cefda1ab4ccadf7ce8ebe'],'accepted_dependency_archives':['d1ca784270fd24970289bcb2f47a90629d383ab326616792542ed6b580d4e594','673b4c1e4999578b9386463140253335bc199c99ba59ff2b9417529021576a13','56befc4b1617c1e03a4e72b02e8a39cc1b148c18f98e14db903ee3d84c8c112b'],'scope':'same complex and mod-1009 marking; rank counts are separate from conditional generic helpers; no global conclusion'}
files['immutable-parents-and-raw-aim.json']=(json.dumps(record,indent=2)+'\n').encode()
files['SHA256SUMS']=''.join(h(v)+'  '+n+'\n'for n,v in sorted(files.items())).encode()
A=p/'H3-U2-The-Same-Original-696-Roster-For-All-21-Real-Owner-Polars-And-Actual-Two-Free-Pivot-For-All-Complex-Directions-Not-A-Finite-Direction-Lift-Work-In-Progress-Dec27.tar.xz';G=p/'git-u2-full-696-real-roster-and-all-prepoint-lifting-with-same-pivots'
with tarfile.open(A,'x:xz')as t:
 for n,v in files.items():i=tarfile.TarInfo(n);i.size=len(v);t.addfile(i,io.BytesIO(v))
for n,v in files.items():put(G/n,v)
os.link(A,G/A.name)
with tarfile.open(A)as t:assert all(t.extractfile(n).read()==v for n,v in files.items())
print(A.name,A.stat().st_size,len(files),h(A.read_bytes()))
