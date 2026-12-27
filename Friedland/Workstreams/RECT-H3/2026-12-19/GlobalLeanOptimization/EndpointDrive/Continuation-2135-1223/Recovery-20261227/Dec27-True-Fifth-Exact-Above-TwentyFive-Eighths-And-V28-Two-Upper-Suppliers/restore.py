from pathlib import Path as P
import os,subprocess,fcntl,json,time,hashlib
p=P.cwd(); paths=[P(v) for v in os.environ['H3_ROOT_LEAN_PATH'].split(':')]; env=dict(os.environ,PATH=os.environ['H3_LEAN_BIN']+':'+os.environ['PATH'],LEAN_PATH=str(p)+':'+os.environ['H3_ROOT_LEAN_PATH'])
subprocess.run(['sha256sum','--strict','--quiet','-c','SHA256SUMS'],check=True)
for n,pin in json.loads((p/'parent-pins.json').read_text()).items():
 f=next(d/(n+'.olean') for d in paths if (d/(n+'.olean')).exists());assert hashlib.file_digest(f.open('rb'),'sha256').hexdigest()==pin,n
for n in (p/'source-order.txt').read_text().splitlines():
 with open(os.environ['H3_LEAN_LOCK'],'a') as l:
  fcntl.flock(l,fcntl.LOCK_EX)
  while int(next(s.split()[1] for s in P('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')))<7500000:time.sleep(2)
  subprocess.run(['leanchecker','-v',n],check=True,env=env);print('COLD_TRUE_GRID',n,flush=True)
