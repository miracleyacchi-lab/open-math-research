from pathlib import Path as P
import sys,hashlib,tarfile,os,time,subprocess as sp,fcntl,re,json,signal
p=P(__file__).resolve().parent;b=p.parent/'restored-h3-1227';base=P(sys.argv[1]);arc=P(sys.argv[2]);ck=p/'cold-remote-verified-official-U1-and-U2';ck.mkdir(exist_ok=False);hs=lambda x:hashlib.sha256(x).hexdigest();assert arc.parent.name=='remote-cold' and arc.read_bytes()==(p/arc.name).read_bytes() and hs(arc.read_bytes())==sys.argv[3]
with tarfile.open(arc) as t:
 for e in t:
  assert e.isfile() and not P(e.name).is_absolute() and '..' not in P(e.name).parts
  f=ck/e.name;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(t.extractfile(e).read())
for line in (ck/'SHA256SUMS').read_text().splitlines():
 h,n=line.split('  ',1);assert hs((ck/n).read_bytes())==h
for s in (ck/'delta').glob('*.olean'):
 assert s.stat().st_ino!=(p/'selected'/s.name).stat().st_ino
phys=(p.parent/'h3-recovery-1227/recovered-root-physical.path').read_text().strip()
for how in ['audit','K']:
 with (b/'lean.lock').open('a') as lock:
  signal.signal(signal.SIGALRM,lambda *args:sys.exit(75));signal.alarm(360)
  while True:
   fcntl.flock(lock,fcntl.LOCK_EX)
   if int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])>=7500000:break
   fcntl.flock(lock,fcntl.LOCK_UN);time.sleep(2)
  signal.alarm(0);st=time.monotonic();r=sp.run([sys.executable,str(ck/'restore.py'),str(b/'toolchain/lean-4.33.1-linux/bin'),str(base),phys,how],stdout=(ck/(how+'.log')).open('w'),stderr=sp.STDOUT,timeout=145)
 dt=time.monotonic()-st;(ck/(how+'.time')).write_text(f'wall={dt:.3f} exit={r.returncode}\n');print(how,dt,r.returncode,flush=True);assert not r.returncode,(ck/(how+'.log')).read_text()
if 'sorryAx' in (ck/'audit.log').read_text():raise ValueError('sorryAx')
print('remote SHA and physical separate directory confirmed',hs(arc.read_bytes()),flush=True)
