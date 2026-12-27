from pathlib import Path
import os,tarfile,hashlib,fcntl,subprocess,time
d=Path(__file__).resolve().parent;b=d.parent/'restored-h3-1227';c=d/'cold46';c.mkdir(exist_ok=False);p=next((d/'remote46').glob('*.xz'));sha=lambda p:hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
assert sha(p)==sha(d/p.name)=='161bbe2cb73aa474e86fd6eb83c6caf4e910ce7733f76ca08ca8b30f84e11c36'
for z in [p,d/p.name]:os.setxattr(z,'user.library-file-version',b'0')
with tarfile.open(p) as t:t.extractall(c,filter='data')
parents=str(d/'cold-official200')+':'+(d.parent/'h3-recovery-1227/recovered-root-physical.path').read_text().strip()
with (b/'lean.lock').open() as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 while int(next(s.split()[1] for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')))<7500000:time.sleep(1)
 env={**os.environ,'PATH':str(b/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],'H3_FIRST200_PHYSICAL_PARENTS':parents}
 t=time.monotonic();r=subprocess.run(['bash',c/'restore.sh'],cwd=c,env=env,timeout=240,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);print(r.stdout.decode());print('COLD_EXIT',r.returncode,'elapsed',time.monotonic()-t);assert r.returncode==0
