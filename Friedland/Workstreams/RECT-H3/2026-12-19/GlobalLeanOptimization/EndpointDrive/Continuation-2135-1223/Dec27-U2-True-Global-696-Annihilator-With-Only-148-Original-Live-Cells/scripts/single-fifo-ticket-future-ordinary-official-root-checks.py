"""Future H3 roots only. One shared FIFO ticket for ordinary strict + type/axioms + independent K.
No unchecked shell or arbitrary commands. Intended input is a manifest stored beside an individual module.
Never invoke for an already running ticket. This is NOT an independent off-line restore by itself.
"""
import argparse,fcntl,hashlib,json,os,re,signal,subprocess as S,sys,time
from pathlib import Path as P
def H(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(b,s):
 if not b:raise ValueError(s)
def mem():return int(re.search(r'MemAvailable:\s*(\d+)',P('/proc/meminfo').read_text())[1])
def build(spec):
 m=json.loads(spec.read_text());d=spec.resolve().parent;root=P(__file__).resolve().parent.parent;base=root/'restored-h3-1227'
 n=m['module'];require(re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*',n),'invalid module')
 terms=m['terms'];require(len(terms)>0 and len(set(terms))==len(terms),'empty/duplicate exact type audit')
 s=d/(n+'.lean');a=d/(n+'.audit.lean');obj=d/(n+'.olean')
 require(H(s)==m['source_sha256'] and H(a)==m['audit_sha256'],'unmatched source/audit input')
 envpath=m['physical_path'];dirs=[P(x) for x in envpath.split(':')]
 for mod,sha in m['parent_objects'].items():
  rel=mod.replace('.','/')+'.olean';p=next(q/rel for q in dirs if (q/rel).is_file());require(H(p)==sha,mod)
 require((base/'toolchain/lean-4.33.1-linux/bin/leanchecker').exists(),'missing fixed checker')
 env={**os.environ,'LEAN_PATH':str(d)+':'+envpath,'PATH':str(base/'toolchain/lean-4.33.1-linux/bin')+':'+os.environ['PATH']}
 share=base/'lean.lock';require(share.is_file(),'missing common lock');floor=7500000
 def verify(k):
  stamp=d/(k+'.time');log=d/(k+'.log')
  if not stamp.exists():return False
  require(stamp.read_text().strip().endswith('exit=0') and log.is_file() and obj.is_file(),f'{k}: preserve failed attempt, diagnose before any retry')
  if 'expected_raw_sha256' in m:require(H(obj)==m['expected_raw_sha256'],'cold object differs from warm')
  if k=='audit':
   txt=log.read_text();require(not re.search(r'sorryAx|ofReduceBool|nativeDecide|error:',txt),'disallowed axioms or diagnostic')
   for term in terms:
    mt=re.search(re.escape("'"+term+"'")+r'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)',txt)
    require(mt is not None,term+' not audited')
    aa=mt.group(1);require(not aa or {v.strip() for v in aa.split(',')}<={'propext','Classical.choice','Quot.sound'},term+' axioms')
  return True
 cmds=[('strict',['lean','-j1','-M6000','-DwarningAsError=true','-o',n+'.olean',s.name]),('audit',['lean','-j1','-M6000','-DwarningAsError=true',a.name]),('K',['leanchecker','-v',n])]
 missing=[(k,c)for k,c in cmds if not verify(k)]
 if not missing:print('verified: no re-execution',H(obj));return 0
 def wait_expired(*_):raise TimeoutError('shared FIFO wait')
 wait_start=time.monotonic()
 with share.open('a') as lock:
  while True:
   signal.signal(signal.SIGALRM,wait_expired);signal.alarm(max(1,1400-int(time.monotonic()-wait_start)))
   try:fcntl.flock(lock.fileno(),fcntl.LOCK_EX)
   except TimeoutError:print('FIFO timed out; no new stage started',flush=True);return 75
   finally:signal.alarm(0)
   if mem()>=floor:break
   fcntl.flock(lock.fileno(),fcntl.LOCK_UN)
   if time.monotonic()-wait_start>1400:print('memory floor; no new stage started',flush=True);return 75
   time.sleep(2)
  print('one FIFO ticket held for',','.join(k for k,_ in missing),flush=True)
  for k,cmd in missing:
   if verify(k):continue
   # Do not queue three times. If unrelated memory pressure persists, release safely,
   # preserving preceding successes for a true no-recompile resume.
   for _ in range(21):
    if mem()>=floor:break
    time.sleep(1)
   if mem()<floor:print('memory threshold before '+k+'; previous successes preserved',flush=True);return 75
   start=time.monotonic()
   with (d/(k+'.log')).open('x') as out:
    rc=S.run(['timeout','140',*cmd],cwd=d,env=env,stdout=out,stderr=S.STDOUT).returncode
   (d/(k+'.time')).write_text(f'wall={time.monotonic()-start:.3f} exit={rc}')
   print(k,(d/(k+'.time')).read_text(),flush=True)
   if rc:return rc
   verify(k)
 print('verified raw',H(obj),flush=True);return 0
if __name__=='__main__':
 c=argparse.ArgumentParser(description=__doc__)
 c.add_argument('spec',type=P,help='JSON next to module and audit; immutable raw-parent and source pins')
 sys.exit(build(c.parse_args().spec))
