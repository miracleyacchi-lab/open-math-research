from pathlib import Path as P
import numpy as np,itertools,json,hashlib,fcntl,tarfile,io,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
n0='U2AnEntireFixedOriginalIntegerMarkedProjectionCircuitLiftsThroughEveryRationalPivotWithGoodReductionAndAnyWitnessedMinorRemainsNonzeroOverTheOriginalComplexFieldDec27';n1='U2EveryTrueNormalizedGaussianChartOnTheSameOriginalPhysicalMarksHasOneCommonInverseWhoseSmallAndComplexImagesAreExactlyTheChosenOriginalPivotsDec27';pilot=next(s.glob('U2TheTrueOriginalMarkedSevenOwnerMatricesOnEachOfTheTwelveAt696PayTheFullPostmarkFourteenNotJustAChosenSlopeAtSender1AndReceiver0Dec27.lean')).stem
m1=next(s.glob('U2EveryNativeOriginalOwnerAtThe696Marks*CompactRowWordsR2.lean')).stem;m2=next(s.glob('U2TheOriginalThreeTrueFourBySeventyFourReceiverQuotientsAtThe696MarksSeeExactlyFourInitialPhysicalImagesWithOneSharedLastOwnerSlotNative63Dec27.lean')).stem
nc='U2TheLiteralFactorForEveryActualOriginalPostmarkFourteenAt696IsTheSameReceiverQuotientTimesItsSevenDimensionalOriginalOwnerPlaneTimesItsUnchangedSenderKernelCoordinatesDec27'
sc='import '+m1+'\nimport '+m2+'''
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
/-- Numbers 0,1,2 mean the three true matched senders at physical rows
1,3,5. The last sender stays at the literal row 6 and starts at owner 63. -/
def ownerOfOriginalFourteen696 (s:Fin 4)(i:Fin 11):Fin 74:=
 if h:s.val<3 then ⟨21*s.val+10+i.val,by have :=i.isLt;omega⟩
 else ⟨63+i.val,by have :=i.isLt;omega⟩
def genuinePhysicalPostmarkFourteenFlat696(s:Fin 4)(q:Fin 3):Matrix (Fin 11)(Fin 4×Fin 3) K:=
 fun i z=>((receiverFourQuotient696 q * ownerTruePlane696 (ownerOfOriginalFourteen696 s i)) *
     (fullSenderKernelThree696 s).submatrix
       (fun j:Fin 7=>(⟨7*i.val+j.val,by have :=i.isLt;have :=j.isLt;omega⟩:Fin 77)) id) z.1 z.2
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
'''
put(s/(nc+'.lean'),sc.encode())
# Start with only 1/11 real owner identities, not 11 separate concurrent tickets.
nr='U2TheFirstTrueOwnerPlane10AtSenderOneAndReceiverZeroActuallyPaysItsTwelveLiteralPostmarkFourteenCoefficientsFromTheOneOriginalMarkingAt696Dec27'
sv='import '+nc+'\nimport '+pilot+'''
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S1R0
open Matrix
set_option maxHeartbeats 7500000
set_option maxRecDepth 24000
theorem first_true_marked_owner10_has_the_twelve_specified_entries_only_from_its_genuine_receiver_quotient_owner_seven_plane_and_sender_kernel_at_the_same_696_marking:
 ∀j:Fin 4×Fin 3,genuinePhysicalPostmarkFourteenFlat696 0 0 0 j=actualFlat 0 j:=by
 have h:∀j:Fin 4×Fin 3,ZMod.val (genuinePhysicalPostmarkFourteenFlat696 0 0 0 j)=ZMod.val (actualFlat 0 j):=by decide +kernel
 exact fun j=>ZMod.val_injective 1009 (h j)
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27.S1R0
'''
put(s/(nr+'.lean'),sv.encode())
# Verify ALL twelve choose original rows 0..9, same two free columns 10/11,
# and the same three receiver components (rows0/1, all column pairs).
base=d/'true-6117-projective-whole-four-senders-by-three-receivers-physical-witnesses';manifest=json.loads((base/'manifest.json').read_text());vals=[];p0=1009
def md(A):
 A=A.copy()%p0;ret=1
 for j in range(len(A)):
  s0=j+np.where(A[j:,j]!=0)[0][0]
  if s0!=j:
   A[[j,s0]]=A[[s0,j]];ret=-ret
  q=int(A[j,j]);ret=(ret*q)%p0
  r=pow(q,-1,p0)
  if j+1<len(A):A[j+1:]=(A[j+1:]-((A[j+1:,j]*r)%p0)[:,None]*A[j])%p0
 return int(ret%p0)
for note in manifest['pairs']:
 sr,rr=note['sender'],note['receiver'];j=json.loads((base/('source-pair-%d-%d.json'%(sr,rr))).read_bytes());assert j['free-flat-slots']==[10,11]and j['minor-rows-0,1-and-columns-2,3']==[[0,1,0,1],[0,1,0,2],[0,1,1,2]]
 F=np.array(j['F11x12']);A=F[:10,:10];q=md(A);assert q;Q=np.array(j['squared-cross-squared-three-rows'])
 # Multiply normalized basis by det A; quadratics scale by det(A)^2 and
 # the determinant of their 3x3 coefficient matrix therefore by det(A)^6.
 delta=md((Q*pow(q,2,p0))%p0);assert delta==note['det3']*pow(q,6,p0)%p0!=0
 vals.append({'actual-original-sender':sr,'actual-original-receiver':rr,'det-first-ten-by-ten':q,'det-three-quadrics-after-denominator-clearing':delta,'raw-source-SHA':note['SHA256']})
detlist=d/'original-sixth-power-determinant-and-physical-ten-row-chart-for-every-genuine-postmark-fourteen-on-696.json';put(detlist,(json.dumps({'all-have-same-real-pivot-rows-and-columns':list(range(10)),'common-two-free-columns':[10,11],'each-postmark-direction-field-check':'nonzero pivot times denominator-cleared three-quadrics determinant, no unjustified map F1009->C','pairs':vals},indent=2)+'\n').encode())
names=[n0,n1,nc,nr];deps=[[],[n0],[],[nc,pilot]];prior=[10.12,10.14,10.04,10.17];Q=d/'original696-one-lane-heavy-queue.json'
with (d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=Q.read_bytes();its=json.loads(raw);assert not {r['name']for r in its}&set(names);put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw)
 tmp=Q.with_suffix('.literal-owner-plane-pivot-and-two-field-residue');tmp.write_text(json.dumps(its+[dict(name=n,action='warm',priority=q,requires=req)for n,q,req in zip(names,prior,deps)],indent=2)+'\n');tmp.replace(Q)
ps=list(dict.fromkeys([s,p/'actual-clipped-14319',*map(P,(p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':'))]));rec={}
for n,ds in zip(names,deps):
 b=(s/(n+'.lean')).read_bytes();imports=[l[7:]for l in b.decode().splitlines()if l.startswith('import ')and l[7:]not in ds];old={}
 for imp in imports:
  pt=imp.replace('.','/')+'.olean';f=next(x/pt for x in ps if (x/pt).is_file());old[imp]=h(f.read_bytes())
 rec[n]={'src':h(b),'fixed-parents':old,'depends':ds}
data={'fixed-source-parent-SHAs.json':(json.dumps(rec,indent=2)+'\n').encode(),'native-identical-chart-first-ten-and-all-field-determinants.json':detlist.read_bytes(),'generate.py':P(__file__).read_bytes(),'NOTES.txt':b'Not kernel verified yet. Every one of the twelve genuine 696 tables uses the very same 10 x 10 pivot and the same three quadrics on the same 2x3 submatrix, with distinct nonzero scalar determinants. Algebraic denominator-clearing multiplies the second determinant by det(pivot)^6. Core source builds a common paired ring for all actual rational nodes and their honest finite residues, and only its certified-unit determinants may be inverted. Does not transport arbitrary F1009 matrix identities to complex. The next mathematical obligation is to install the exact original 622/74/owner/sender/receiver rational chart in this paired ring and apply the small determinants at all pairs. No claim of original grid at this stage.\n'}
for n in names:data['sources/'+n+'.lean']=(s/(n+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();a=p/'H3-U2-Same-Real-Postmarked-6117-Circuit-At-Every-Finite-and-Complex-Pivot-and-the-Twelve-Genuine-696-Common-Ten-Row-Quadratic-Determinants-Source-Only-Dec27.tar.xz'
with tarfile.open(a,'x:xz')as tf:
 for k,v in sorted(data.items()):z=tarfile.TarInfo(k);z.size=len(v);tf.addfile(z,io.BytesIO(v))
g=p/'git-u2-true-paired-reductions-and-the-twelve-common-denominator-cleared-696-chart-determinants';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
os.link(a,g/a.name)
with tarfile.open(a)as tf:assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(a.name,a.stat().st_size,len(data),h(a.read_bytes()),[(v['det-first-ten-by-ten'],v['det-three-quadrics-after-denominator-clearing'])for v in vals])
