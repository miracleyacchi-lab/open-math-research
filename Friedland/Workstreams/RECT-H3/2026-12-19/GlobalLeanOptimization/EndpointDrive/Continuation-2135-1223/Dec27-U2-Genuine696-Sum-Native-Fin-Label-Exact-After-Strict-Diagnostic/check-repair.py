from pathlib import Path as P
import json,hashlib,re,os,fcntl
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';H=lambda b:hashlib.sha256(b).hexdigest();cfg=d/'original696-one-lane-heavy-queue.json';ext=d/'compact-696-future-native-family-module-variants.json'
n=next(x.stem for x in q.glob('U2TheSevenActualMixedFloorRowsAtThe696Marks*CW2ExactSenderInputsR2.lean'));l=p/'future-ordinary-units'/n;log=(l/'strict.log').read_text()
assert 'exit=1'in(l/'strict.time').read_text() and log.count('error:')==2 and all(x in log for x in ('literal696slot','concreteMatchedSlot696','concreteLastSlot696'))
old=(q/(n+'.lean')).read_text()
a='simpa only [senderLabel696,dif_pos hz]';b='simpa only [senderLabel696,dif_pos hz,literal696slot,concreteMatchedSlot696]';c='simpa only [senderLabel696,dif_neg hz]';e='simpa only [senderLabel696,dif_neg hz,literal696slot,concreteLastSlot696]'; assert old.count(a)==old.count(c)==1;new=old.replace(a,b).replace(c,e);rn=n+'SumLabelR3'
def put(f,b):
 if f.exists():assert f.read_bytes()==b,f
 else:f.write_bytes(b)
with(d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk.fileno(),fcntl.LOCK_EX);prev=cfg.read_bytes();v=json.loads(prev);M={n:rn};again=True
 while again:
  again=False
  for t in v:
   k=t['name']
   if t['action']!='warm'or k in M:continue
   if any(m in M for m in t['requires']):
    assert not(p/'future-ordinary-units'/k/'source-inputs.json').exists()and not(q/(k+'.olean')).exists(),k
    M[k]=k+'SL3';again=True
 put(q/(rn+'.lean'),new.encode())
 for x,y in M.items():
  if x==n:continue
  v0=(q/(x+'.lean')).read_text();v0='\n'.join('import '+M.get(w[7:],w[7:])if w.startswith('import ')else w for w in v0.split('\n'));put(q/(y+'.lean'),v0.encode())
 for t in v:
  if t['action']=='warm':t['name']=M.get(t['name'],t['name']);t['requires']=[M.get(k,k)for k in t['requires']]
  if t['name']==rn:t['priority']=11.
 base=json.loads((d/'compact-owner-physical-source-replacement-map.json').read_bytes())['currentUnissuedVariants'];e=json.loads(ext.read_bytes())if ext.exists()else {};base.update(e)
 for orig,cur in base.items():
  if cur in M:e[orig]=M[cur]
 e.update(M)
 for f,buf in [(cfg,prev)]+([(ext,ext.read_bytes())] if ext.exists()else []):
  put(d/'immutable-queue-snapshots'/(H(buf)+'.json'),buf)
 tmp=ext.with_suffix('.sender-inputs-'+str(os.getpid()));tmp.write_text(json.dumps(e,indent=2)+'\n');tmp.replace(ext)
 tmp=cfg.with_suffix('.true-sender-inputs-'+str(os.getpid()));tmp.write_text(json.dumps(v,indent=2)+'\n');tmp.replace(cfg)
 nd={'diagnosticSHA256':H(log.encode()),'failedOriginal':n,'failedOriginalSourceSHA256':H(old.encode()),'failureKind':'ordinary source Sum case label vs its exact Fin formula for matched and last sender, not mathematical failure','newSourceSHA256':H(new.encode()),'scope':'identical theorem statements and physical rows, two exact Fin label formulas force the identical symbolic index, no previous accepted object recomputed','modifiedModuleNames':M}
 put(d/'true-696-block-physical-label-sum-exact-native-slots-same-type-repair.json',(json.dumps(nd,indent=2)+'\n').encode())
 print(len(M),'necessary variants; old failure preserved, new exact source',H(new.encode()))
