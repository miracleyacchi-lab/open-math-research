from pathlib import Path
import os,sys,time,subprocess,resource,json,fcntl,hashlib
W=Path('/workspace/scratch/2ad3bf610b58');D=W/'h3-dot-fb-window';R=W/'h3-dot-base-recovery/base/v'
for p,h in [(D/'FBPlanRowAttainment.olean','96d345c40c578d08915e1aa19aaa47be136add2840886a4308cbc574be64d2b2'),(D/'SelectedActualPlanMini2039.olean','d8c99de26e361e3dc2f3e0e033d3a254f9007630f86fcd1d0c140527270e77d3'),(D/'FBHallRows.olean','d39af0570dc633a01e0a931945ad0c4d59cc6b9314158250da6819532a0d70e6'),(D/'FBHallActualMiniPlan.olean','65f99cc8e520eed202d680295eea1b5e3c8e07826252142288dde0aa8eba784e')]:
 assert hashlib.sha256(p.read_bytes()).hexdigest()==h,p
with open(W/'h3-dot-lean.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 for n in range(60):
  mem=int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable:')).split()[1])
  if mem>=5000000:break
  time.sleep(2)
 else:raise SystemExit('memory gate not met, no replay run')
 env=os.environ.copy();env['PATH']=str(R/'runtime/bin')+':'+env.get('PATH','');env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(R/'math/.lake/build/lib/lean')+':'+':'.join(str(x/'.lake/build/lib/lean') for x in (R/'math/.lake/packages').iterdir())+':'+str(D)
 start=time.monotonic()
 def run(name,mode,cmd):
  remaining=55-(time.monotonic()-start)
  if remaining<=0:raise SystemExit('balanced Hall small reserved slot timeout; release lock')
  st=time.monotonic()
  with open(D/(name+'.'+mode+'.log'),'w') as out:
   try:p=subprocess.run(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=remaining)
   except subprocess.TimeoutExpired:
    report={'command':cmd,'returncode':'timeout','seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
    (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);raise SystemExit('balanced Hall small slot timeout; release lock')
  report={'command':cmd,'returncode':p.returncode,'seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
  (D/(name+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);print((D/(name+'.'+mode+'.log')).read_text());sys.stdout.flush()
  if p.returncode:raise SystemExit(p.returncode)
 base=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000']
 for m in ['FBBalancedRowCounts','FBAutoHallRows']:
  run(m,'strict',base+['-o',m+'.olean',m+'.lean'])
  run(m+'Type','type',base+[m+'Type.lean'])
  run(m,'kernel',['leanchecker','-v',m])
 print('BALANCED HALL SMALL ALL PASS seconds',round(time.monotonic()-start,3))
