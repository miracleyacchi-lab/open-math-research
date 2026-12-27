from pathlib import Path
import os,tarfile,hashlib,fcntl,subprocess,time
d=Path(__file__).resolve().parent;b=d.parent/'restored-h3-1227';c=d/'cold47'
with (b/'lean.lock').open() as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 while int(next(s.split()[1] for s in Path('/proc/meminfo').read_text().splitlines() if s.startswith('MemAvailable:')))<7500000:time.sleep(1)
 env={**os.environ,'PATH':str(b/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH'],'N4_HISTORY_AND_45_PATH':':'.join([str(d/'cold45'),str(d/'cold44'),str(d.parent/'u4-1227/remote-stock134-cold/parents'),str(d/'project'),str(d/'n4parents'),(b/'standard-lean-path.txt').read_text().strip(),str(b/'project-3807'),str(b/'parent-193-extra'),str(d.parent/'u2-restore-1227/root-parent-objects')])}
 t=time.monotonic();r=subprocess.run(['bash',c/'restore-partitioned.sh'],cwd=c,env=env,timeout=220,stdout=subprocess.PIPE,stderr=subprocess.STDOUT);print(r.stdout.decode());print('COLD_EXIT',r.returncode,'elapsed',time.monotonic()-t);assert r.returncode==0
