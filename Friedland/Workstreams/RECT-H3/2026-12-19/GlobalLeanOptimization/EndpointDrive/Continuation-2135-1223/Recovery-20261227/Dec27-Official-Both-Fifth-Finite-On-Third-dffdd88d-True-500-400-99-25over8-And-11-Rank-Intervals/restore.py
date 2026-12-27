from pathlib import Path as P
import os,hashlib,json,time,fcntl,subprocess
p=P.cwd();approved=os.environ['H3_ROOT_LEAN_PATH'].split(':');b=os.environ['H3_LEAN_BIN'];assert all(q for q in approved);hh=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
subprocess.run(['sha256sum','--strict','--quiet','-c','SHA256SUMS'],check=True)
for n,h in (json.loads((p/'parent-object-pins.json').read_text()) | json.loads((p/'exact-parent.json').read_text()).get('additional_immediate_parents',{})).items():
 z=next(P(d)/(n+'.olean') for d in approved if (P(d)/(n+'.olean')).is_file());assert hh(z)==h
n=next(p.glob('OfficialH3*.lean')).stem;out=p/'regenerated';out.mkdir(exist_ok=True);env=dict(os.environ,PATH=b+':'+os.environ['PATH'],LEAN_PATH=':'.join([str(out)]+approved));subprocess.run(['cp',str(p/(n+'.lean')),str(out/(n+'.lean'))],check=True)
with open(os.environ['H3_LEAN_LOCK'],'ab') as lk:
 fcntl.flock(lk,fcntl.LOCK_EX)
 while int(next(l.split()[1] for l in P('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))<7500000:time.sleep(2)
 for k,cmd in [('strict',['lean','-j1','-M6000','-DwarningAsError=true','-o',n+'.olean',n+'.lean']),('type',['lean','-j1','-M6000','-DwarningAsError=true',str(p/'AuditOriginalOfficialH3AndAllOtherLiveRowsDec27.lean')]),('K',['leanchecker','-v',n])]:
  t=time.monotonic();log=out/(k+'.cold.log')
  with log.open('xb') as o:v=subprocess.run(cmd,cwd=out,env=env,stdout=o,stderr=subprocess.STDOUT,timeout=540)
  rec={'seconds':round(time.monotonic()-t,3),'exit':v.returncode,'original_object_sha256':hh(p/(n+'.olean'))};(out/(k+'.cold.json')).write_text(json.dumps(rec)+'\n')
  assert v.returncode==0 and not any(z in log.read_text() for z in ['PANIC','error:','sorryAx']),(k,v.returncode)
  if k=='strict':assert hh(out/(n+'.olean'))==hh(p/(n+'.olean'))
  print(k,rec,flush=True)
(out/'complete-physical.path').write_text(env['LEAN_PATH']+'\n');(out/'cold-official-sha256.txt').write_text(hh(out/(n+'.olean'))+'\n')
