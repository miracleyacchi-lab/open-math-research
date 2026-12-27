from pathlib import Path as P
import hashlib,json,fcntl,io,tarfile,os
d=P(__file__).parent;p=d.parent;s=p/'selected';h=lambda b:hashlib.sha256(b).hexdigest()
def put(f,v):
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
n0='U2TheOriginalPrivateAndSharedRowsForEveryHonestFerrerMixedBlockAreInAChronologicalBijectionAndEveryAllowedSharedCoefficientPrecedesItsTrueSenderDec27';n1='U2EveryConcreteDedicatedAndSharedMarkedGaleArrayRespectingItsTruePhysicalOwnerGraphHasTheNativeFloorSupportAtTheChronologicalRowAndAllBaseAndExtraColumnOrdinalsDec27';names=[n0+'TypeNameR2',n1+'TypeNameR2'];n2source=(s/(n1+'.lean')).read_text().replace('import '+n0+'\n','import '+names[0]+'\n').replace('(k:=k)\n     rw [floor','(c:=k)\n     rw [floor')
put(s/(names[0]+'.lean'),(s/(n0+'.lean')).read_text().replace('rw [Nat.succ_mul, Nat.mul_comm y x]','rw [Nat.succ_mul y x, Nat.mul_comm y x]').replace('(bs i u j miss).not_gt h','(not_lt_of_ge (le_of_lt (bs i u j miss))) h').encode())
put(s/(names[1]+'.lean'),n2source.encode())
paths=list(dict.fromkeys([s,p/'actual-clipped-14319',p/'true-twelve-originals',p/'cold-joint',*map(P,(p.parent/'u4-1227/officialad63b391.physical.path').read_text().strip().split(':'))]));entry={};ins=[];prev=next(s.glob('U2TheTrueChronologicalOrderOfAllPrivateAndSharedRows*Dec27.lean')).stem
for rank,n in enumerate(names):
 f=s/(n+'.lean');imports=[ln[7:]for ln in f.read_text().splitlines()if ln.startswith('import ')];requires=[];old={}
 for m in imports:
  if m in names+[prev]:requires.append(m);continue
  rel=m.replace('.','/')+'.olean';obj=next(k/rel for k in paths if (k/rel).is_file());old[m]=h(obj.read_bytes())
 entry[n]={'src':h(f.read_bytes()),'needs-new':requires,'exact-already-present-object-SHAs':old};ins.append(dict(name=n,action='warm',priority=[12.28,12.29][rank],requires=requires))
queue=d/'original696-one-lane-heavy-queue.json'
with (d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk,fcntl.LOCK_EX);raw=queue.read_bytes();items=json.loads(raw);assert not {u['name']for u in items}&set(names);put(d/'immutable-queue-snapshots'/(h(raw)+'.json'),raw)
 for u in items:
  if u['name'].startswith('U2TheMatchedBeforeQuotientMatricesOnTheGenuine696Table'):assert u['priority']==14.35;u['priority']=10.03
  if u['name'].startswith('U2TheActualOriginal518By518JointGaleImplicationAt696UsesOnly'):assert u['priority']==14.45;u['priority']=10.035
 temp=queue.with_suffix('.same-graph-coordinate-proof-scheduled-once');temp.write_text(json.dumps(items+ins,indent=2)+'\n');temp.replace(queue)
j=d/'true-sender-dedicated-and-shared-row-order-bijection-and-original-all-native-floor-coordinates.json';put(j,(json.dumps(entry,indent=2)+'\n').encode());data={'notes.txt':b'Only source. For arbitrary x>0, y>=0, p>=0, the true shared row j is at j+(p+1)floor(j*x/y) (vacuous if y=0), and an actual sender/private block i starts at i(p+1)+ceil((i+1)y/x). Every genuine extra continues to mean k*m+i and each base owner slot m*r+q. No projective (13)/(14), full #133 supply, or official cut follows from these arithmetic coordinate identities by themselves. Original sources preserved and distinct R2 mathlib argument references selected before validation.\n','source-data.json':j.read_bytes(),'assemble.py':P(__file__).read_bytes()}
for name in names:data['source/'+name+'.lean']=(s/(name+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+k+'\n' for k,v in sorted(data.items())).encode();a=p/'H3-U2-Actual-Unrounded-Ferrers-Row-and-Slot-Permutations-of-All-Private-and-Shared-Physical-Owners-With-The-Original-M2-Floor-Support-Source-Only-Dec27.tar.xz'
if not a.is_file():
 with tarfile.open(a,'x:xz')as tf:
  for k,v in sorted(data.items()):q=tarfile.TarInfo(k);q.size=len(v);tf.addfile(q,io.BytesIO(v))
g=p/'git-u2-original-floor-permutations-and-same-table';g.mkdir(exist_ok=True)
for k,v in data.items():f=g/k;f.parent.mkdir(exist_ok=True,parents=True);put(f,v)
if not(g/a.name).exists():os.link(a,g/a.name)
with tarfile.open(a)as tf:assert len(tf.getmembers())==len(data);assert all(tf.extractfile(k).read()==v for k,v in data.items())
print(a.name,a.stat().st_size,len(data),h(a.read_bytes()))
