from pathlib import Path as P
import json,hashlib,re,os,fcntl
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';H=lambda b:hashlib.sha256(b).hexdigest();cfg=d/'original696-one-lane-heavy-queue.json';ext=d/'compact-696-future-native-family-module-variants.json'
n=next(x.stem for x in q.glob('U2TheSevenActualMixedFloorRowsAtThe696Marks*Dec27CW2.lean'));l=p/'future-ordinary-units'/n;log=(l/'strict.log').read_text()
assert 'exit=1'in(l/'strict.time').read_text()and'flattenOriginalSenderCoordinates696 ?lab ?u'in log and 'senderInputs696 z u' in log and log.count('error:')==1
old=(q/(n+'.lean')).read_text();a=' · intro z;funext i\n   rw [sblock,';b=' · intro z;funext i\n   change (unweightedOriginalSenderBlock696 z *ᵥ flattenOriginalSenderCoordinates696 (senderLabel696 z) u) i=0\n   rw [sblock,';assert old.count(a)==1;new=old.replace(a,b);rn=n+'ExactSenderInputsR2'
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
    M[k]=k+'ES2';again=True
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
 nd={'diagnosticSHA256':H(log.encode()),'failedOriginal':n,'failedOriginalSourceSHA256':H(old.encode()),'failureKind':'ordinary rewrite match at reducible senderInputs abbreviation, not a mathematical counterexample/OOM/timeout','newSourceSHA256':H(new.encode()),'scope':'identical theorem statements and physical rows, one explicit definitional expansion, no previous accepted object recomputed','modifiedModuleNames':M}
 put(d/'true-696-block-single-explicit-sender-input-same-type-repair.json',(json.dumps(nd,indent=2)+'\n').encode())
 print(len(M),'necessary variants; old failure preserved, new exact source',H(new.encode()))
