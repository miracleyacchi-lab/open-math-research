from pathlib import Path as P
import fcntl,re,json,os,hashlib
d=P(__file__).resolve().parent;p=d.parent;s=p/'selected';f=d/'original696-one-lane-heavy-queue.json';orig='U2EachActualPhysicalGroupOfOriginalMarkedOwnerPolarsHasExactlyItsSumOfRanksMinusTheRankOfItsLiteralSumForTheUnroundedFourteenDec27';r=p/'future-ordinary-units'/orig;log=(r/'strict.log').read_text();assert log.count('SupSet Type')==3 and log.count('Unknown constant `Submodule.mem_bot.')==2
sha=lambda b:hashlib.sha256(b).hexdigest()
def put(path,v):
 if path.is_file():assert path.read_bytes()==v,path
 else:path.write_bytes(v)
with(d/'queue-configuration-source-additions.lock').open('a')as l:
 fcntl.flock(l,fcntl.LOCK_EX);r0=f.read_bytes();items=json.loads(r0);mp={orig:orig+'RankTypeR2'};advance=True
 while advance:
  advance=False
  for it in items:
   n=it['name']
   if it['action']=='warm' and n not in mp and any(k in mp for k in it['requires']):
    assert not (p/'future-ordinary-units'/n/'source-inputs.json').exists();mp[n]=n+'RankTypeR2';advance=True
 for n,new in mp.items():
  source=(s/(n+'.lean')).read_text()
  text='\n'.join('import '+mp.get(line[7:],line[7:]) if line.startswith('import ')else line for line in source.split('\n'))
  for W,T,K in [('U i','K','V'),('T i','K','V'),('T i','ℂ','V'),('(U i ⊓ l.ker : Submodule K V)','K','V'),('(U i ⊓ D : Submodule K V)','K','V'),('(U (slots (.inl (x,i))) ⊓ l.ker : Submodule ℂ V)','ℂ','V')]:
   for binder in ['i','i:I']:
    old='finrank '+T+' (⨆'+binder+','+W+')';rep='finrank '+T+' (⨆'+binder+','+W+' : Submodule '+T+' '+K+')';text=text.replace(old,rep)
  text=text.replace('Submodule.mem_bot.mpr','(Submodule.mem_bot K).mpr').replace('Submodule.mem_bot.mp','(Submodule.mem_bot K).mp')
  assert text!=source,n
  put(s/(new+'.lean'),text.encode())
 for it in items:
  if it['action']=='warm':it['name']=mp.get(it['name'],it['name']);it['requires']=[mp.get(m,m)for m in it['requires']]
 put(d/'immutable-queue-snapshots'/(sha(r0)+'.json'),r0);tmp=f.with_suffix('.literal-owner-sup-typed');tmp.write_text(json.dumps(items,indent=2)+'\n');tmp.replace(f)
 rec={'actual_measured_error_SHA':sha(log.encode()),'failed_source':orig,'original_input_number_or_mark_changed':False,'revisions':mp,'new_sources':{n:sha((s/(n+'.lean')).read_bytes()) for n in mp.values()}}
 put(d/'original-owner-hyperplane-rank-coercion-R2-consumer-source-SHAs-and-first-ordinary-diagnostic.json',(json.dumps(rec,indent=2)+'\n').encode())
 print(len(mp),sha((s/(mp[orig]+'.lean')).read_bytes()))
