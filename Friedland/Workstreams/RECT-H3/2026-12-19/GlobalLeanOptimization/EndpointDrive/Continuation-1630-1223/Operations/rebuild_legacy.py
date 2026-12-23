from pathlib import Path
import csv,hashlib,os,subprocess,fcntl
R=Path('h3-recovery-1630').resolve();D=R/'legacy';STD=(R/'STD-LEAN-PATH').read_text().strip(); BIN=R/'toolchain/lean-4.33.1-linux/bin'; rr={a['module']:a for a in csv.DictReader((R/'P50/contents/h3-root-1140/FiveM18Fresh/ACTUAL-FINAL-CLOSURE.tsv').open(),delimiter='\t')}; env=dict(os.environ,LEAN_PATH=str(D)+':'+STD,PATH=str(BIN)+':'+os.environ['PATH']); lock=R/'lean.lock'
for m in (R/'legacy-order.txt').read_text().splitlines():
 src=D/(m+'.lean'); out=D/(m+'.olean'); exp=rr[m]['sha256'];
 if not src.is_file(): print('MISSING',m,flush=True);break
 if out.is_file():
  h=hashlib.sha256(out.read_bytes()).hexdigest();assert h==exp,(m,h,exp);continue
 with lock.open('a') as l:
  fcntl.flock(l,fcntl.LOCK_EX)
  mem=int(next(x.split()[1] for x in Path('/proc/meminfo').read_text().splitlines() if x.startswith('MemAvailable:')));assert mem>=4450000
  with (D/(m+'.recovery.strict.log')).open('w') as f:r=subprocess.run(['python3',str(R/'process_metrics.py'),'timeout','22',str(BIN/'lean'),'-j1','-M3350','-DwarningAsError=true','-o',out.name,src.name],cwd=D,env=env,stdout=f,stderr=subprocess.STDOUT)
  fcntl.flock(l,fcntl.LOCK_UN)
 if r.returncode!=0: print('STOP',m,r.returncode,flush=True);break
 h=hashlib.sha256(out.read_bytes()).hexdigest(); print(m,h,'EXACT' if h==exp else 'MISMATCH',flush=True)
 if h!=exp:out.rename(D/(m+'.unmatched.olean'));break
