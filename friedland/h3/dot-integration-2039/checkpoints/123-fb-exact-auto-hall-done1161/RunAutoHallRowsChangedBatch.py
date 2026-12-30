from pathlib import Path
import os,sys,time,subprocess,resource,json,fcntl,hashlib
W=Path('/workspace/scratch/2ad3bf610b58');D=W/'h3-dot-fb-window';R=W/'h3-dot-base-recovery/base/v';F=W/'h3-dot-integration-verified/selected-finite-core-2039-v1'
assert len(sys.argv)==2 and sys.argv[1] in ['generic','with-actual']
for p,h in [(D/'FBPlanRowAttainment.olean','96d345c40c578d08915e1aa19aaa47be136add2840886a4308cbc574be64d2b2'),(D/'SelectedActualPlanMini2039.olean','d8c99de26e361e3dc2f3e0e033d3a254f9007630f86fcd1d0c140527270e77d3'),(D/'FBHallRows.olean','d39af0570dc633a01e0a931945ad0c4d59cc6b9314158250da6819532a0d70e6'),(D/'FBHallActualMiniPlan.olean','65f99cc8e520eed202d680295eea1b5e3c8e07826252142288dde0aa8eba784e'),(D/'FBBalancedRowCounts.olean','bb972a8c1b1432f0337dccf468cac2eb1eea037f9596654d84642b391a2b9b31'),(D/'FBBalancedRowCounts.lean','f6d2e3b2e1b436ab20d0dd203d63ae60808fb6c18712ef6c9ef35296d2ae6995'),(D/'FBBalancedRowCountsType.lean','e8b4b1b84e655fe0bc35dceb3aad23f6d02dcb167af6021221dc7f1b6b5ddf76'),(D/'FBAutoHallRows.lean','54e4446661979407ff57b108e99096caa4470e570b9d696fb4f52f02986cc787'),(D/'FBAutoHallRowsType.lean','a58f70ee2e8cebcf52fa4b956a89f12dd794c82dedb46a83b7715b4245f5d7ea')]:
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
if sys.argv[1]=='with-actual':
 for p,h in [(F/'SelectedActualFiniteCore2039.olean','3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f'),(D/'FBHallExistingCheckPlan.olean','f5bceea169f509fbe51438072b549a4966851b0dc2ed2b444757e1942dc65c99'),(D/'FBHallExistingVerifier.olean','4f4bc62a4201783fbff2323129a6ac5d2c6f198a6edfa7ea64524c5846970f4e'),(D/'FBNatDigitEncode.olean','8803ed60348b2e0624551140cc843ea189e4e15e0b6b6d34aad22097027c824a'),(D/'FBHallFirstPlanWitness.olean','a4862b60394cb8abbb9f281345904ba06675ecaf38c9044bc989004cf3f2fc10'),(D/'FBAutoDone1161.lean','8bf5dfc1c51d59c5dab5bd4ecd9627bdb934e5c5587fd736488966d9a47028ba'),(D/'FBAutoDone1161Type.lean','f29d9aed1bc2b66bc42f75c97eb509bb2b3250e1e6fc195c722c7e5b3b0001ce')]:
  assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
with open(W/'h3-dot-lean.lock','r+') as lock:
 try:fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 except BlockingIOError:raise SystemExit('shared lock already acquired; no replay started')
 start=time.monotonic()
 env=os.environ.copy();env['PATH']=str(R/'runtime/bin')+':'+env.get('PATH','');env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(R/'math/.lake/build/lib/lean')+':'+':'.join(str(x/'.lake/build/lib/lean') for x in (R/'math/.lake/packages').iterdir())+':'+str(D)
 def run(name,mode,cmd,gate):
  remaining=55-(time.monotonic()-start)
  if remaining<=0:raise SystemExit('overall 55s lock slot expired')
  mem=int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable:')).split()[1])
  if mem<gate:raise SystemExit('memory gate not met; release lock, no proof run')
  st=time.monotonic()
  with open(D/(name+'.'+mode+'.log'),'w') as out:
   try:p=subprocess.run(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=remaining)
   except subprocess.TimeoutExpired:
    report={'command':cmd,'returncode':'timeout','seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
    (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);raise SystemExit('overall reserved slot timeout; release lock')
  report={'command':cmd,'returncode':p.returncode,'seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
  (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);print((D/(name+'.'+mode+'.log')).read_text());sys.stdout.flush()
  if p.returncode:raise SystemExit(p.returncode)
 def module(m,actual=False):
  base=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M4800' if actual else '-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000']
  gate=6200000 if actual else 5000000
  run(m,'strict',base+['-o',m+'.olean',m+'.lean'],gate)
  run(m+'Type','type',base+[m+'Type.lean'],gate)
  run(m,'kernel',['leanchecker','-v',m],gate)
  print('MODULE ALL PASS',m,hashlib.sha256((D/(m+'.olean')).read_bytes()).hexdigest(),flush=True)
 module('FBAutoHallRows')
 print('BALANCED HALL GENERIC ALL PASS seconds',round(time.monotonic()-start,3),flush=True)
 if sys.argv[1]=='with-actual':
  env['LEAN_PATH']+=':'+str(F)
  module('FBAutoDone1161',True)
 print('ALL REQUESTED MODULES PASS seconds',round(time.monotonic()-start,3),flush=True)
