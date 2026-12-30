import os,sys,time,subprocess,resource,json,pathlib,fcntl,hashlib
W=pathlib.Path('/workspace/scratch/2ad3bf610b58');D=W/'h3-dot-fb-window';R=W/'h3-dot-base-recovery/base/v';F=W/'h3-dot-integration-verified/selected-finite-core-2039-v1';
for path,digest in [(F/'SelectedActualFiniteCore2039.olean','3b491adc368b20f6ec6eb5bfbfc85b4bb49083de6dd2fea32236776effde060f'),(D/'SelectedActualPlanMini2039.olean','d8c99de26e361e3dc2f3e0e033d3a254f9007630f86fcd1d0c140527270e77d3'),(D/'FBHallActualMiniPlan.olean','65f99cc8e520eed202d680295eea1b5e3c8e07826252142288dde0aa8eba784e'),(D/'FBHallRows.olean','d39af0570dc633a01e0a931945ad0c4d59cc6b9314158250da6819532a0d70e6')]:
 assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,path
with open(W/'h3-dot-lean.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 for x in range(60):
  mem=int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable:')).split()[1])
  if mem>=6200000: break
  time.sleep(2)
 else: raise SystemExit('memory gate not met, no Lean execution')
 env=os.environ.copy();env['PATH']=str(R/'runtime/bin')+':'+env.get('PATH','');env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(R/'math/.lake/build/lib/lean')+':'+':'.join(str(x/'.lake/build/lib/lean') for x in (R/'math/.lake/packages').iterdir())+':'+str(D)+':'+str(F)
 mode=sys.argv[1] if len(sys.argv)>1 else 'strict';f=sys.argv[2] if len(sys.argv)>2 else 'FBWeightedRowBalance'
 if mode=='strict':cmd=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M4800','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000','-o',f+'.olean',f+'.lean']
 elif mode=='kernel':cmd=['leanchecker','-v',f]
 else:cmd=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M4800','-DwarningAsError=true','-Ddebug.skipKernelTC=false',f+'.lean']
 st=time.monotonic()
 with open(D/(f+'.'+mode+'.log'),'w') as out:
  p=subprocess.run(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=100)
 report={'command':cmd,'returncode':p.returncode,'seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
 (D/(f+'.'+mode+'.stats')).write_text(json.dumps(report)+'\n');print(report);print((D/(f+'.'+mode+'.log')).read_text());sys.exit(p.returncode)
