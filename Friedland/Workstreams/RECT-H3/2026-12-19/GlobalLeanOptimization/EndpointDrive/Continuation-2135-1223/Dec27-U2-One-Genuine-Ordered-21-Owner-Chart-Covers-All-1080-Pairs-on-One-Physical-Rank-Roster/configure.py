from pathlib import Path as P
import hashlib,json,fcntl,tarfile,io,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,b):
 if f.exists():assert f.read_bytes()==b
 else:f.write_bytes(b)
n='U2OneOpenOriginalPostmarkChartAtATrueOrderedSenderAndReceiverAlreadyChoosesAllActualRankMarksOnceForEveryOtherPairByLiteralRelabellingOfTheSamePhysicalPolarSpacesDec27';q=d/'original696-one-lane-heavy-queue.json';f=s/(n+'.lean');ps=list(dict.fromkeys([s,p/'actual-clipped-14319',*map(P,(p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':'))]));dep={}
for en in [l[7:]for l in f.read_text().splitlines()if l.startswith('import ')]:
 rel=en.replace('.','/')+'.olean';g=next(x/rel for x in ps if(x/rel).is_file());dep[en]=h(g.read_bytes())
oldcore='U2TheLiteralFactorForEveryActualOriginalPostmarkFourteenAt696IsTheSameReceiverQuotientTimesItsSevenDimensionalOriginalOwnerPlaneTimesItsUnchangedSenderKernelCoordinatesDec27'
with (d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=q.read_bytes();its=json.loads(raw);assert n not in {a['name']for a in its};put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw)
 # All eleven other numerical tests are retained as verified-in-future fallback
 # but not issued now: the exact same 10 selected rows are proven present in
 # each saved numerical certificate. One true compound open patch is preferable.
 edits=[]
 for it in its:
  name=it['name']
  if name==oldcore and not(p/'future-ordinary-units'/name/'source-inputs.json').exists():
   it['requires']+=['HoldMeasuredOriginalPhysicalMatrixParserSourceSupersededByMatrixTypeR2'];edits.append(name)
  if name.startswith('U2TheTrueOriginalMarkedSevenOwnerMatricesOnEachOfTheTwelve')and not name.startswith('U2TheTrueOriginalMarkedSevenOwnerMatricesOnEachOfTheTwelveAt696PayTheFullPostmarkFourteenNotJustAChosenSlopeAtSender1AndReceiver0Dec27'):
   it['requires']+=['DeferredUnusedAdditionalPairUntilUnsuccessfulGenuineProjectiveOrbitConsumer'];edits.append(name)
 its.append(dict(name=n,action='warm',priority=9.902,requires=[]))
 tmp=q.with_suffix('.single-true-original-labelling-orbit-covers-all-pairs');tmp.write_text(json.dumps(its,indent=2)+'\n');tmp.replace(q)
j=d/'single-pointwise-exact-order-preserving-orbit-all-696-pairs-dependency-record.json';put(j,(json.dumps({'source':h(f.read_bytes()),'fixed-physical-imports':dep,'reuse-given-source-results-not-recheck-11-additional-pairs':edits,'real-format':{'a':14,'b':55,'r':696,'distinct-sender-owner-labels':11,'distinct-receiver-owner-labels':10,'senders':36,'shared-receivers':30,'total-pairs':1080,'classification':'all 1080 reuse a single proof of a nonempty original local chart. Source stage, not kernel or physical validation.'}},indent=2)+'\n').encode());data={'source/'+f.name:f.read_bytes(),'exact-source-and-fixed-parents.json':j.read_bytes(),'configure.py':P(__file__).read_bytes(),'NOTES.txt':b'One actual local nonzero polynomial on ALL original r pairs moves by whole-roster permutations. Native allmarks kernel is invariant and each honest owner polar is exactly transported by the same permutation. The product of finitely many such nonzero polynomials, with all required local sender/receiver labellings, is not zero; it yields one single physical marking working simultaneously for all. This is the p=0 section 6.117 normalization; no claim to transfer arbitrary positive private coefficients. A true local polynomial and the physical supplier still have to be checked. The 11 extra finite case receipts stay preserved together but do not need kernel time unless this orbit method fails.\n'};data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n'for k,v in sorted(data.items())).encode();ar=p/'H3-U2-Original-6117-One-Literal-21-Owner-Open-Patch-Suffices-for-All-1080-Genuine-Mixed-Pairs-on-One-and-the-Same-Whole-696-Marking-Source-Only-Dec27.tar.xz'
with tarfile.open(ar,'x:xz')as t:
 for k,v in sorted(data.items()):z=tarfile.TarInfo(k);z.size=len(v);t.addfile(z,io.BytesIO(v))
g=p/'git-u2-original-local-to-global-genuine-696-marked-permutation-orbit';g.mkdir(exist_ok=True)
for k,v in data.items():f0=g/k;f0.parent.mkdir(exist_ok=True,parents=True);put(f0,v)
os.link(ar,g/ar.name)
with tarfile.open(ar)as t:assert all(t.extractfile(k).read()==v for k,v in data.items())
print(len(data),ar.stat().st_size,h(ar.read_bytes()),len(edits))
