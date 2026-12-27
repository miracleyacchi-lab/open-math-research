from pathlib import Path
import os,subprocess,time,resource,json,hashlib,fcntl,datetime,sys
d=Path(__file__).resolve().parent;p=d.parents[1];b=p/'restored-h3-1227';tb=b/'toolchain/lean-4.33.1-linux/bin';stage=json.loads((d/'stage-plan.json').read_text()); sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
rootPath=(p/'h3-recovery-1227/recovered-root-physical.path').read_text().strip()
prefix=[p/'h3-recovery-1227/u5-port-join/library-562-readback/separate',p/'u3-1227/cold-official-bank89',p/'u3-1227/cold-any89',p/'u3-1227/cold-bank89',p/'u4-1227/actual-fourth-cold/objects',p/'u2-restore-1227/cold-remote-verified-official-U1-and-U2/delta',p/'u1-1227/cold-official200']
dirs=[d/'stages'/f"{q['step']:02}"for q in stage]
e=os.environ.copy();e.update(PATH=str(tb)+':'+e['PATH']); lean=str(tb/'lean')
lp=':'.join(map(str,dirs+[d]+prefix))+':'+rootPath;e.update(LEAN_PATH=lp,LEAN_KERNEL_PATH=lp,H3_VERIFIED_REAL_PROVIDERS=lp)
def run(cwd,tag,cmd,t): 
 now=time.monotonic(); print(datetime.datetime.now(datetime.timezone.utc).isoformat(),cwd.name,tag,flush=True)
 with (cwd/(tag+'.log')).open('w')as out:
  try:z=subprocess.run(cmd,cwd=cwd,env=e,stdout=out,stderr=subprocess.STDOUT,timeout=t).returncode
  except subprocess.TimeoutExpired:z=124
 res=dict(exit=z,wall=round(time.monotonic()-now,3),peakKiB=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss);(cwd/(tag+'.time')).write_text(json.dumps(res)+'\n')
 if z:print((cwd/(tag+'.log')).read_text()[-600:]);sys.exit(z)
 return res
def lock():
 while True:
  f=(b/'lean.lock').open('a');fcntl.flock(f,fcntl.LOCK_EX)
  if int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))>=7500000:return f
  f.close();time.sleep(3)
gen=d/'PhysicalNamesReplay.lean'
if not (d/'gen-strict.time').is_file() or json.loads((d/'gen-strict.time').read_text())['exit']!=0:
 with lock():run(d,'gen-strict',[lean,'-j1','-M5450','-DwarningAsError=true','-o','PhysicalNamesReplay.olean',str(gen)],40)
for q,sd in zip(stage,dirs):
 if (d/'HOLD-NEW-STAGES').exists():
  print('NEW STAGES HELD FOR SHORT OFFICIAL K, no new ticket',flush=True);sys.exit(0)
 m=q['unit']; accepted=sd/'verified.json';op=sd/(m+'.olean')
 if accepted.is_file():
  assert json.loads(accepted.read_text())['object']==sha(op);continue
 print(datetime.datetime.now(datetime.timezone.utc).isoformat(),'queued single shared slot',q['step'],flush=True)
 with lock():
  br=sd/'body-checked.json'
  if br.is_file():
   bc=json.loads(br.read_text());assert bc['object']==sha(op) and bc['declarations']==q['count'];ck=bc['checked']
  else:
   ck=run(sd,'checked-body',[lean,'-j1','-M5450','-DwarningAsError=true','--run',str(gen),'check','parents.txt','donors.tsv','roots.txt',m,str(op)],240)
   assert 'STOCK_KERNEL_REPLAY_DO_CHECK_TRUE '+str(q['count'])+'\n' in (sd/'checked-body.log').read_text()
   br.write_text(json.dumps(dict(object=sha(op),checked=ck,declarations=q['count']),indent=2)+'\n')
  kk=run(sd,'independent-K',[str(tb/'leanchecker'),'-v',m],240)
 assert ('replaying '+m) in (sd/'independent-K.log').read_text()
 accepted.write_text(json.dumps(dict(object=sha(op),declarations=q['count'],raw=q['rawBytes'],checked=ck,k=kk),indent=2)+'\n')
 print('ACCEPTED',q['step'],q['count'],sha(op),flush=True)
with lock():
 run(d,'exact-all-six',[lean,'-j1','-M5450','-DwarningAsError=true','VerifiedTailExpectedType.lean'],75)
 m='U3TheEntireOriginalThirdWithEveryExistingGuardReducesToASingleBoundedBoxFromTheTrueAllAxisTailDec27';run(d,'strict-residual',[lean,'-j1','-M5450','-DwarningAsError=true','-o',m+'.olean',m+'.lean'],75);run(d,'exact-residual',[lean,'-j1','-M5450','-DwarningAsError=true','VerifiedEntireResidualExpectedType.lean'],75);run(d,'residual-K',[str(tb/'leanchecker'),'-v',m],100)
print('ALL TRUE THIRD GUARDS FINITE BOX',sha(d/(m+'.olean')),flush=True)
