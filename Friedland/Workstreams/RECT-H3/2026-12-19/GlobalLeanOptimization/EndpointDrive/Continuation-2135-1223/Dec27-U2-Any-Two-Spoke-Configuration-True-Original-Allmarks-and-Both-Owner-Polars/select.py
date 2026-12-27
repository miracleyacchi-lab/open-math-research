from pathlib import Path as P
import hashlib,tarfile,json,fcntl,os,io
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,v):
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
old=['U2InEveryOriginalTwoSpokePhysicalMarkingEachDenseOwnersTwoPolarRowsAndAllOtherRankMarksAreExactlyThirteenTypeGroupSumsAndTheTrueMarkedDifferencesWithNoSevenPlaneSupplierDec27','U2EachOriginalDenseOwnerInAnyTwoSpokeRankRosterIsExactlyTheTrueFullPolarRepresentedByOneScalarPerPhysicalColumnWithOnlyTheOtherDenseDifferencesAndItsOwnGroupEquationsDec27'];ns=[n+'OriginalRankR2'for n in old]
for n,n2 in zip(old,ns):
 v=(s/(n+'.lean')).read_text().replace('import '+old[0]+'\n','import '+ns[0]+'\n').replace('simp [firstDense,SpokeTable,mul_ite,sub_mul]\n ring','simp [firstDense,SpokeTable,mul_ite,sub_mul] <;> ring').replace('simp [mul_ite]\n ring','simp [mul_ite] <;> ring')
 put(s/(n2+'.lean'),v.encode())
pars=next(s.glob('U2AnyActualUnrestrictedRawFieldPeriodConstrainsTheSumOfTheTrueMarkedNativePolarDimensionsWithNoGenericityAssumptionDec26R4.olean'))
q=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=q.read_bytes();o=json.loads(raw);assert not {j['name']for j in o}&set(ns);put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw);o+= [dict(name=ns[0],priority=9.905,action='warm',requires=[]),dict(name=ns[1],priority=9.906,action='warm',requires=[ns[0]])];t=q.with_suffix('.original-two-spoke-rows-and-common-generic-nodal-polar');t.write_text(json.dumps(o,indent=2)+'\n');t.replace(q)
rec={'raw-input-D55O21-case':'459a0bc3d614c12106bc0e4439fd68069c6e8fb0b93752eda95ccddb097526d5','common-physical-entire-allmarks-and-both-definition':{pars.stem:h(pars.read_bytes())},'source':{k:h((s/(k+'.lean')).read_bytes()) for k in ns},'new-case-values':{'n':36,'r':696,'a':14,'b':55,'free-dense-cell-count':110,'forbidden-unit-cells':660,'whole-rank':36,'each-owner':'13 original y bills and 35 remaining actual differences on literal 55 scalar slots','rank-on-original-11x12-projective-score':10,'det3-on-canonical-3-quadrics':234},'counted-as-official':False};data={'two-spoke-original-provenance-and-layout.json':(json.dumps(rec,indent=2)+'\n').encode(),'select.py':P(__file__).read_bytes(),'NOTES.txt':b'Arbitrary field, arbitrary dimensions, whole r original mark list. These are mathematical sources, not independently verified yet. The whole global nodal constraint survives unchanged, including EVERY outside unit-mark and every original dense mark. For owner t its left-polar forces the two surviving coefficients F0j=-X_t[g(j)]h(j), F_leaf=h(j). Right polars are a group sums; the hub is their linear combination. Other dense marks provide real weighted differences. The result is necessary AND sufficient for the actual full two-sided native polar. No rank/dimension/blanket genericity premise. Source only, not a cut/closure.\n'}
for n in ns:data['source/'+n+'.lean']=(s/(n+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();a=p/'H3-U2-Arbitrary-Format-Genuine-Two-Spoke-Full-Rank-List-and-Exact-All-Owner-Two-Sided-Physical-Polar-With-No-Abstract-Plane-Supplier-Source-Only-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(data.items()):i=tarfile.TarInfo(k);i.size=len(v);tf.addfile(i,io.BytesIO(v))
g=p/'git-u2-universal-two-spoke-owner-and-all-actual-mark-iff';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(len(data),a.stat().st_size,h(a.read_bytes()))
