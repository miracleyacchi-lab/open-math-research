from pathlib import Path
import os,sys,time,subprocess,resource,json,fcntl,hashlib
W=Path('/workspace/scratch/2ad3bf610b58');D=W/'h3-dot-fb-window';R=W/'h3-dot-base-recovery/base/v';F=W/'h3-dot-integration-verified/selected-finite-core-2039-v1'
assert len(sys.argv)==3, 'pass exact accepted FBBalancedRowCounts and FBAutoHallRows object SHA values'
for p,h in [(D/'FBBalancedRowCounts.olean',sys.argv[1]),(D/'FBAutoHallRows.olean',sys.argv[2]),(D/'FBHallExistingCheckPlan.olean','f5bceea169f509fbe51438072b549a4966851b0dc2ed2b444757e1942dc65c99'),(F/'SelectedActualFiniteCore2039.olean','3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f'),(D/'FBNatDigitEncode.olean','8803ed60348b2e0624551140cc843ea189e4e15e0b6b6d34aad22097027c824a'),(D/'FBHallFirstPlanWitness.olean','a4862b60394cb8abbb9f281345904ba06675ecaf38c9044bc989004cf3f2fc10'),(D/'SelectedActualPlanMini2039.olean','d8c99de26e361e3dc2f3e0e033d3a254f9007630f86fcd1d0c140527270e77d3'),(D/'FBHallRows.olean','d39af0570dc633a01e0a931945ad0c4d59cc6b9314158250da6819532a0d70e6'),(D/'FBHallActualMiniPlan.olean','65f99cc8e520eed202d680295eea1b5e3c8e07826252142288dde0aa8eba784e')]:
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
with open(W/'h3-dot-lean.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 mem=int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable:')).split()[1])
 if mem<6200000:raise SystemExit('memory gate not met, release lock; no proof run')
 env=os.environ.copy();env['PATH']=str(R/'runtime/bin')+':'+env.get('PATH','');env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(R/'math/.lake/build/lib/lean')+':'+':'.join(str(x/'.lake/build/lib/lean') for x in (R/'math/.lake/packages').iterdir())+':'+str(D)+':'+str(F)
 start=time.monotonic()
 def run(name,mode,cmd):
  remaining=55-(time.monotonic()-start)
  if remaining<=0:raise SystemExit('actual-auto-done1161 reserved slot timeout; release lock')
  st=time.monotonic()
  with open(D/(name+'.'+mode+'.log'),'w') as out:
   try:p=subprocess.run(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=remaining)
   except subprocess.TimeoutExpired:
    report={'command':cmd,'returncode':'timeout','seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
    (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);raise SystemExit('actual-auto-done1161 slot timeout; release lock')
  report={'command':cmd,'returncode':p.returncode,'seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
  (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);print((D/(name+'.'+mode+'.log')).read_text());sys.stdout.flush()
  if p.returncode:raise SystemExit(p.returncode)
 base=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M4800','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000']
 for m in ['FBAutoDone1161']:
  run(m,'strict',base+['-o',m+'.olean',m+'.lean'])
  run(m+'Type','type',base+[m+'Type.lean'])
  run(m,'kernel',['leanchecker','-v',m])
 print('AUTO DONE1161 ALL PASS seconds',round(time.monotonic()-start,3))
