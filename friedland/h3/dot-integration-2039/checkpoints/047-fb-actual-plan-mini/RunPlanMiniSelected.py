from pathlib import Path
import os,sys,time,subprocess,resource,json,fcntl,hashlib
W=Path('/workspace/scratch/2ad3bf610b58');D=W/'h3-dot-fb-window';R=W/'h3-dot-base-recovery/base/v';F=W/'h3-dot-integration-verified/selected-finite-core-2039-v1'
builder=F/'BuildSelectedActualCore2039.lean'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(builder)=='d67d4d80d90322cf1e3f3bf92a656c0b4a12032698ea9b424415b53253e37c21'
for l in (D/'PlanMiniSelected-providers.sha256').read_text().splitlines():
 digest,p=l.split('  ',1);assert sha(p)==digest,(p,digest)
for l in (D/'PlanMiniSelected-stdlib-direct-seal.tsv').read_text().splitlines()[1:]:
 module,p,size,digest=l.split('\t');p=W/p;assert p.stat().st_size==int(size) and sha(p)==digest,(module,p)
# Use the EXACT accepted declaration copier. No inherited project modules import.
# Caller must schedule after F type/K and with explicit parent lock authorization.
with open(W/'h3-dot-lean.lock','r+') as lock:
 fcntl.flock(lock,fcntl.LOCK_EX)
 for n in range(60):
  mem=int(next(l for l in open('/proc/meminfo') if l.startswith('MemAvailable:')).split()[1])
  if mem>=5000000:break
  time.sleep(2)
 else:raise SystemExit('memory gate not met, no replay run')
 env=os.environ.copy();env['PATH']=str(R/'runtime/bin')+':'+env.get('PATH','');env['LEAN_NUM_THREADS']='1';env['LEAN_PATH']=str(R/'math/.lake/build/lib/lean')+':'+':'.join(str(x/'.lake/build/lib/lean') for x in (R/'math/.lake/packages').iterdir())+':'+str(D)
 cmd=['lean','--load-dynlib='+str(R/'runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000','-DmaxHeartbeats=6000000','--run',str(builder),'SelectedActualPlanMini2039',str(D/'PlanMiniSelected-roots.txt'),str(D/'PlanMiniSelected-providers.txt'),str(D/'PlanMiniSelected-stdlib-imports.txt')]
 st=time.monotonic()
 with open(D/'SelectedActualPlanMini2039.strict.log','w') as out:
  p=subprocess.run(cmd,cwd=D,env=env,stdout=out,stderr=subprocess.STDOUT,timeout=120)
 report={'command':cmd,'returncode':p.returncode,'seconds':round(time.monotonic()-st,3),'peak_rss_KiB':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,'available_before_KiB':mem}
 (D/'SelectedActualPlanMini2039.strict.stats').write_text(json.dumps(report)+'\n');print(report);print((D/'SelectedActualPlanMini2039.strict.log').read_text());sys.exit(p.returncode)
