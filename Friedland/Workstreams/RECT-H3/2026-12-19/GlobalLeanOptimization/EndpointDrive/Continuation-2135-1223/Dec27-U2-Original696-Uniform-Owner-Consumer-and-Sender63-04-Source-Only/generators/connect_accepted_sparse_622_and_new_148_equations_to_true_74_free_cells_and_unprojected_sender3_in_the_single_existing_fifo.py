from pathlib import Path as P
import re,json,hashlib
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';cfg=d/'original696-one-lane-heavy-queue.json'
def only(gl):return next(f for f in q.glob(gl+'.lean')if not f.name.endswith('.audit.lean'))
def wr(f,s):
 if f.exists():assert f.read_bytes()==s,f
 else:f.write_bytes(s)
old=cfg.read_bytes();arr=json.loads(old);names=set(t['name']for t in arr)
sr=only('U2EveryAnnihilatorOfThe696*LiteralSplit770R4').stem
changes={only('U2EveryAnnihilatorOfThe696*Dec27ExactFinCastR2').stem:sr}
for gl in ['U2TheActualOriginal696MarkedSparseBeforechosenGlobal74By148Rows*ExplicitPackedArgsR2','U2ActualSparse696GlobalFirstForwardCertificateNativeOriginalRows*ExplicitPackedArgsR2']:
 for f in q.glob(gl+'.lean'):changes[f.stem.removesuffix('ExplicitPackedArgsR2')]=f.stem
gen=[]
def add(m,priority,variant):
 v=only(m);s=v.read_text();n=m+variant
 for a,b in changes.items():s=s.replace('import '+a+'\n','import '+b+'\n')
 wr(q/(n+'.lean'),s.encode());changes[m]=n
 req=[x for x in re.findall(r'^import (\w+)$',s,re.M) if x.startswith('U2')]
 assert all((q/(x+'.lean')).exists()for x in req)
 if n not in names:arr.append(dict(priority=priority,action='warm',name=n,requires=req));names.add(n)
 gen.append(n)
for f in sorted(q.glob('U2TheTrueRawEvaluationOfThe696*Rows*Dec27.lean')):add(f.stem,26.5,'ExactSparseR4')
add(only('U2TheGlobal696OriginalRankAnnihilator*Dec27').stem,29,'ExactSparseR4')
add(only('U2TheOriginalGlobalAnnihilatorAtAll696RealMarks*Dec27').stem,29.5,'ExactSparseR4')
for gl,pr in [('U2OriginalNative696Sender3BeforeAnyReceiver*Dec27',26.2),('U2Native696GenuineSender3Original04*Dec27',32.5),('U2EveryVectorInTheActualUnprojectedOriginalSender3Kernel*Dec27',33.5)]:
 for f in sorted(q.glob(gl+'.lean')):add(f.stem,pr,'')
sha=lambda b:hashlib.sha256(b).hexdigest()
wr(d/'immutable-queue-snapshots'/(sha(old)+'.json'),old);tmp=cfg.with_suffix('.next');tmp.write_text(json.dumps(arr,indent=2)+'\n');tmp.replace(cfg)
print(len(arr),len(gen),sha(cfg.read_bytes()))
