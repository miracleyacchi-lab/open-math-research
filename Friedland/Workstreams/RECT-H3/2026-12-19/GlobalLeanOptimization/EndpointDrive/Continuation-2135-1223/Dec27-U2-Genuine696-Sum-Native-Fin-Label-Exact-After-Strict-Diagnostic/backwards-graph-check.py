from pathlib import Path as P
import hashlib,json,re,fcntl,os
d=P(__file__).resolve().parent;q=d.parent/'selected';f=d/'original696-one-lane-heavy-queue.json';H=lambda b:hashlib.sha256(b).hexdigest()
with (d/'queue-configuration-source-additions.lock').open('a')as lk:
 fcntl.flock(lk.fileno(),fcntl.LOCK_EX);old=f.read_bytes();v=json.loads(old);T={x['name']:x for x in v if x['action']=='warm'};goals=[]
 for pref in ['U2ExactlyTheTrueSeventyFourPhysicalOwnerForwards','U2TheActualBeforechosen696Owner0Consumes','U2EveryVectorInTheActualUnprojectedOriginalSender3','U2ActualSelectedReceiver0AtTheOriginal696Marking']:
  hit=[n for n in T if n.startswith(pref)];assert len(hit)==1;goals+=hit
 used=set();pins={}
 def walk(n):
  if n in used or n not in T:return
  used.add(n);sf=q/(n+'.lean');raw=sf.read_bytes();pins[n]=H(raw)
  for parent in re.findall(r'^import (\w+)$',raw.decode(),re.M):walk(parent)
 for n in goals:walk(n)
 complement=set(T)-used
 assert len(complement)==2
 cv=next(x for x in complement if x.startswith('U2TheTwoMissingNativePolarRowsAtEvery'));other=next(x for x in complement if x.startswith('U2TheActualOriginalNoPrivateMixedGrid'))
 assert all(not(d.parent/'future-ordinary-units'/x/'source-inputs.json').exists()for x in complement)
 # Forward implication uses any 67 literally selected true rows; no need for the other direction.
 target='U2AtTheOneActualOriginalSparse696MarkingAllSeventyFourTrueOwnerPlanesFourRealSenderKernelsAndThreeRealReceiverBanksGiveTheFullNative133AndUnconditionalCriticalGridFor14By55By630Dec27CW2'
 T[cv]['priority']=95.;T[cv]['requires']=list(dict.fromkeys(T[cv]['requires']+[target]));T[other]['priority']=95.5
 note={'note':'Static actual-import backtrace from the fixed forward assembly and first representative for all 3 families, not a proof or a completion percentage. All 66 sources retained. No existing accepted or issued result disturbed. General mixed V24 theorem remains separate.','sourceCount':len(T),'neededByCurrentFourTemplates':len(used),'actualInductiveGoalTemplates':goals,'neededSourceHashes':pins,'conversePolarNotNeededForForwardRaw':cv,'generalV24SeparateFromFixed696':other,'queueBeforeSHA256':H(old)}
 nf=d/'original-4-target-64-of-66-necessary-source-import-graph-not-acceptances.json';b=(json.dumps(note,indent=2)+'\n').encode()
 if not nf.exists():nf.write_bytes(b)
 s=d/'immutable-queue-snapshots'/(H(old)+'.json')
 if not s.exists():s.write_bytes(old)
 tmp=f.with_suffix('.backwards-only-'+str(os.getpid()));tmp.write_text(json.dumps(v,indent=2)+'\n');tmp.replace(f)
 print(len(used),'needed source modules; converse obligation not needed. No new heavy ticket. General paper route saved separately.')
