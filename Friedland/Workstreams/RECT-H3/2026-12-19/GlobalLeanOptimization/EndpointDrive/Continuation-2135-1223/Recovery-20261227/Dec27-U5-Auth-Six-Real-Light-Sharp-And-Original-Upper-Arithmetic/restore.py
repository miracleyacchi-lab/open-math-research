from pathlib import Path as P
import os,hashlib,subprocess,json,time,fcntl
p=P(__file__).resolve().parent; os.chdir(p);h=lambda f:hashlib.file_digest(f.open('rb'),'sha256').hexdigest();parents=[p]+[P(q) for q in os.environ['H3_ROOT_LEAN_PATH'].split(':')];e=dict(os.environ,PATH=os.environ['H3_LEAN_BIN']+':'+os.environ['PATH'],LEAN_PATH=':'.join(map(str,parents)))
subprocess.run(['sha256sum','--quiet','--strict','-c','SHA256SUMS'],check=True)
for n,w in json.loads((p/'pins.json').read_text()).items():
 f=next(x/(n+'.olean') for x in parents if (x/(n+'.olean')).exists());assert h(f)==w,(n,h(f),w)
with open(os.environ['H3_LEAN_LOCK'],'a') as f:
 fcntl.flock(f,fcntl.LOCK_EX)
 while int(next(l.split()[1] for l in P('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))<7500000:time.sleep(2)
 subprocess.run(['lean','-j1','-M6000','-DwarningAsError=true','audit-true-light.lean'],env=e,check=True)
 for n in (p/'sequence.txt').read_text().splitlines():subprocess.run(['leanchecker','-v',n],env=e,check=True)
print('ALL_SIX_NEW_INDEPENDENT_KERNELS_OK')
