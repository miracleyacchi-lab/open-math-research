from pathlib import Path as P
import subprocess as S,time,sys,json,os,hashlib,re
d=P(__file__).resolve().parent;p=d.parent;sel=p/'selected';cfg=d/'original696-one-lane-heavy-queue.json';state=d/'original696-one-lane-observed-outcomes.tsv'
def one(pattern):return next(x.stem for x in sel.glob(pattern) if not x.name.endswith('.audit.lean'))
def save(f,dat):
 if f.is_file():assert f.read_bytes()==dat,(f,'cannot change frozen source')
 else:f.write_bytes(dat)
six=one('U2AllSixOriginalPost*ConcreteIndexR3.lean');oldTail=one('U2The622ActualTailPairs*ExactFinCastR2.lean')
assert 'both eq' in (p/'future-ordinary-units'/oldTail/'strict.log').read_text()
tail=oldTail+'Exact770R3'
f=sel/(oldTail+'.lean');src=f.read_text();assert src.count('congrArg Fin.val (both eq)')==3
save(sel/(tail+'.lean'),src.replace('congrArg Fin.val (both eq)','congrArg (fun k:Fin 770=>k.val) (both eq)').encode())
qmods=[(oldTail,tail)]
for gl in ['U2EveryAnnihilatorOfThe696*ExactFinCastR2.lean','U2TheSeventyFourGenuineOwnerPolarMaps*ExactFinCastR2.lean','U2TheSevenOriginalGaleEquations*ExactFinCastR2.lean']:
 a=one(gl);b=a+'Exact770R3';txt=(sel/(a+'.lean')).read_text()
 for x,y in qmods:txt=txt.replace('import '+x+'\n','import '+y+'\n')
 save(sel/(b+'.lean'),txt.encode());qmods.append((a,b))
tasks=[]
def add(priority,action,which,deps=()):
 tasks.append(dict(priority=priority,action=action,name=which,requires=list(deps)))
add(5,'warm',tail)
proj=one('U2TheOriginalThreeTrueFourBySeventyFour*Dec27.lean')
add(6,'warm',proj,[six])
for i,(a,b) in enumerate(qmods[1:],1):add(8+i,'warm',b,[tail] if i==1 else [qmods[1][1]])
g=one('U2TheActualSevenBy74IntegralGaleTableAtThePrescribed696Points*Dec27.lean');add(15,'warm',g)
for pat in ['H3-U2-Independent-K-Verified-Genuine-Original-Raw-696-True-Sparse-Marks*','H3-U2-Independent-K-Verified-Genuine-Physical-Common-Original-Mark-List-and-Genuine-All-Receiver*','H3-U2-Independent-K-Verified-Genuine-Actual-Common-Mark-Complex-Nodal*']:add(18,'cold',next(p.glob(pat+'tar.xz')).name)
for gl in ['U2EveryOneOfThe74RealOwnerPolarCharts*Dec27.lean','U2TheTwoMissingNativePolarRowsAtEveryOneOfThePrescribed696OwnerMarks*Dec27.lean']:add(21,'warm',one(gl))
packed=one('U2AllLiteralSparseNativeF1009RowProducts*ExplicitPackedArgsR2.lean')
add(24,'warm',packed)
global0=one('U2TheActualOriginal696MarkedSparseBeforechosenGlobal74By148Rows*ExplicitPackedArgsR2.lean')
add(25,'warm',global0,[packed])
for st,ed in [(0,15),(16,31),(32,47),(48,63),(64,73)]:
 a=f'U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows{st}Through{ed}Dec27'
 S.run([sys.executable,str(d/'repair-exact-argument-boundary-on-genuine-no-carry-lemma-and-lazily-lift-native-input-source.py'),a],check=True)
 add(26,'warm',a+'ExplicitPackedArgsR2',[global0])
add(28,'warm',one('U2EveryActuallyVerifiedLeftRowReductionOnTheOriginalSparseF1009Stack*Dec27.lean'))
add(30,'warm',one('U2TheActualOriginalNoPrivateMixedGrid*EntireGroupOnceR3.lean'))
save(cfg,(json.dumps(tasks,indent=2)+'\n').encode()) if not cfg.exists() else None
if '--configure' in sys.argv:sys.exit(0)
# Never interrupt the live R3 test. An ordinary transaction reads this marker ONLY before admission.
mark='U2-622-physical-770-cast-diagnosis-divert-after-six-R3-custody';hold=p/'hold-new-U2-checks-until-U5-U4'
assert(p/'future-ordinary-units'/six/'source-inputs.json').is_file()
if not hold.exists():hold.write_text(mark+'\n')
assert hold.read_text().strip()==mark
oldlog=d/'true-six-revised-and-actual-622-source-forwards-continued.log';start=time.monotonic()
while 'unissued; previous priority hold'not in oldlog.read_text():
 if time.monotonic()-start>2400:sys.exit('prior R3 holder not confirmed released; no duplicate')
 time.sleep(1)
assert hold.read_text().strip()==mark
hold.rename(d/'preserved-marker-after-six-edges-R3-before-622-770-fix')
pause=d/'pause-future-actual-696-checks'
def record(n,k,rc):
 with state.open('a')as o:o.write(f'{time.strftime("%Y-%m-%dT%H:%M:%S%z")}\t{k}\t{rc}\t{n}\n')
 print('actual-native-696-sequential',k,n,rc,flush=True)
while True:
 if pause.exists():sys.exit(75)
 items=sorted(json.loads(cfg.read_bytes()),key=lambda t:t['priority'])
 done={l.split('\t')[3].strip() for l in state.read_text().splitlines()}if state.exists()else set()
 it=next((t for t in items if t['name']not in done and all((sel/(dep+'.olean')).is_file()for dep in t['requires'])),None)
 if it is None:print('All currently unblocked original 696 tasks handled, no duplicate attempt.',flush=True);break
 n,k=it['name'],it['action']
 if k=='warm':
  if (sel/(n+'.olean')).exists():record(n,k,'reuse');continue
  if (p/'future-ordinary-units'/n/'strict.time').exists():record(n,k,'prior diagnostic, no replay');continue
  cmd=[sys.executable,str(p/'one-ordinary-math-unit-without-duplicate-work-on-original-twelve-and-all-true-physical-banks-after-official-cold.py'),n]
 else:
  assert k=='cold' and (p/'remote-cold'/n).is_file()
  cmd=[sys.executable,str(p/'cold-return-and-record-portable-k-genuine-locals-after-three-box.py'),n,'--run']
 rc=S.run(cmd).returncode
 if rc==75:print('unstarted wait/hold; retained in queue',n,flush=True);sys.exit(75)
 record(n,k,rc)
