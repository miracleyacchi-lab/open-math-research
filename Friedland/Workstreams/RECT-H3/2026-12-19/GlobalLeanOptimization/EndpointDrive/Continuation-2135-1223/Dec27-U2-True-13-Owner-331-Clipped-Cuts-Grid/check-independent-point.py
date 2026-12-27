from pathlib import Path
import sys,os,subprocess as sp,tarfile,fcntl,time,re,hashlib,signal
here=Path(__file__).resolve().parent
if (here/'hold-new-U2-checks-until-U5-U4').is_file():
 print('U5/U4 priority: no new U2 check/lock ticket held', flush=True);sys.exit(75)
base=here.parent/'restored-h3-1227'; d=here/'actual-clipped-14319';logs=here/'actual-clipped-14319-logs'; logs.mkdir(exist_ok=True)
m=next(x for x in sorted(d.glob(sys.argv[1]+'*.lean')) if not x.name.endswith('.audit.lean')).stem
f=d/(m+'.lean'); s=f.read_text();ns=re.search('^namespace (.+)',s,re.M)[1]; names=re.findall('^theorem (\w+)',s,re.M)
(d/(m+'.audit.lean')).write_text('import '+m+'\n'+''.join('#check @'+ns+'.'+n+'\n#print axioms '+ns+'.'+n+'\n' for n in names))
std=(base/'standard-lean-path.txt').read_text().strip()
env={**os.environ,'LEAN_PATH':':'.join([str(d),std,str(base/'project-3807')]+sys.argv[2:]),'PATH':str(base/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH']}
if m.startswith('U2TheThirteen'):
 env['LEAN_PATH']=':'.join([str(d),str(here.parent/'u3-1227/cold-bank89'),str(here.parent/'u3-1227/cold-eleven89'),(here.parent/'h3-recovery-1227/recovered-root-physical.path').read_text().strip()])
if m.startswith(('ActualOfficialRoot','ActualU1CurrentAndAllU2')):
 verified=here.parent/'h3-recovery-1227/recovered-root-physical.path'
 expected=here.parent/'h3-recovery-1227/closure-missing12.txt'
 assert verified.is_file() and expected.exists() and not expected.read_text().strip()
 if m.startswith('ActualU1CurrentAndAllU2'):
  assert len(sys.argv)==3, 'needs the already accepted U1 physical dir'
  u1=Path(sys.argv[2]).resolve();parent=f.read_text().splitlines()[0].split()[1]
  assert (u1/(parent+'.olean')).is_file() and not (u1/(parent+'.olean')).is_symlink()
  env['LEAN_PATH']=str(d)+':'+str(u1)+':'+verified.read_text().strip()
 else:env['LEAN_PATH']=str(d)+':'+verified.read_text().strip()
 assert (here.parent/'h3-recovery-1227/verified-root-overlay/ActualScalar661HighFiveSixLowerThirdNineSharp51AndLiveFA22ExactSplitDec26.olean').is_file()
for n,cmd in [('strict',['lean','-j1','-M3350','-DwarningAsError=true','-o',m+'.olean',m+'.lean']),('audit',['lean','-j1','-M3350','-DwarningAsError=true',m+'.audit.lean']),('K',['leanchecker','-v',m])]:
 prev=logs/(m+'.'+n+'.time')
 if prev.exists() and prev.read_text().endswith('exit=0'):
  assert (d/(m+'.olean')).is_file() and (logs/(m+'.'+n+'.log')).is_file()
  print('reusing existing '+n+' success',prev.read_text(),flush=True);continue
 with (base/'lean.lock').open('a') as lock:
  def times_up(signum,frame):raise TimeoutError("fair queue busy")
  signal.signal(signal.SIGALRM,times_up);signal.alarm(1200)
  try:
   while True:
    fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
    if int(re.search(r'MemAvailable:\s*(\d+)',Path('/proc/meminfo').read_text())[1])>=7500000:break
    fcntl.flock(lock.fileno(),fcntl.LOCK_UN);time.sleep(2)
  except TimeoutError:
   print('shared slot or memory still busy; no Lean failure',flush=True);sys.exit(75)
  finally:signal.alarm(0)
  if m.startswith(('ActualOfficialRoot','ActualU1CurrentAndAllU2','U2TheThirteen')):
   cmd=[('-M6000' if v=='-M3350' else v) for v in cmd]
  out=logs/(m+'.'+n+'.log'); wall=logs/(m+'.'+n+'.time')
  st=time.monotonic();p=sp.run(['timeout','115',*cmd],cwd=d,env=env,stdout=out.open('w'),stderr=sp.STDOUT)
  wall.write_text(f'wall={time.monotonic()-st:.3f} exit={p.returncode}')
  print(n,p.returncode,wall.read_text().strip(),out.read_text()[-1790:] if p.returncode else '',flush=True)
  if p.returncode:sys.exit(p.returncode)
print('object',hashlib.sha256((d/(m+'.olean')).read_bytes()).hexdigest())
