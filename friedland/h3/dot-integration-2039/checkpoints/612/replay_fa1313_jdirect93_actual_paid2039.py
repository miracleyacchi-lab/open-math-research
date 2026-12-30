#!/usr/bin/env python3
"""Exact original accepted j13 singleton guarded paid adapter; no old proof replay or new table scan."""
from pathlib import Path
import sys,hashlib,json,shutil,subprocess,fcntl,re,argparse
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-only-exact-j13-paid93'],required=True);a=p.parse_args();R=a.workspace.resolve();D=Path(__file__).resolve().parent;W=a.output.resolve();assert D.is_relative_to(R) and W.is_relative_to(R) and not W.exists()
 m=D/'SOURCE.sha256';assert SHA(m)==a.source_manifest_sha256
 for l in m.read_text().splitlines():
  h,n=l.split('  ',1);f=(D/n).resolve();assert f.is_relative_to(D) and SHA(f)==h
 plan=json.loads((D/'PLAN.json').read_text());assert SHA(D/'PLAN.json')=='be4682a0a4af177c06951befc314c7119d3c1991a5971ce59eda59367cca4027' and plan['prior_manifest_sha256']=='0432faea3a644ad5fc1a7ef6fb9b6397c8ab79d3a2874de36c38ea40e1681bb5'
 dirs=[]
 for z in plan['imports_pins']:
  q=(R/z['dir']).resolve();assert q.is_relative_to(R);mf=q/z['manifest'];assert SHA(mf)==z['sha256']
  for l in mf.read_text().splitlines():
   h,n=l.split('  ',1);f=(q/n).resolve();assert f.is_relative_to(q) and SHA(f)==h
  for n,h in z['status_pins'].items():assert SHA(q/n)==h and 'K_exit=0' in (q/n).read_text().splitlines()
  if q not in dirs:dirs.append(q)
 root=dirs[0];assert SHA(root/'SelectedActualFAJDirectLowStage0022039.olean')==plan['prior_object_sha256']=='1ad2bbc953d3c4fb2e9a5882ddc7cbc09ad31575c37fc1029da29b63c42d5bb5';assert 'ROOT EXACT RAW LEVEL/TYPE/VALUE PASS FACombo.j13' in (root/'selected.type.log').read_text().splitlines();assert 'AXIOMS FACombo.j13 #[propext, Classical.choice, Quot.sound]' in (root/'selected.type.log').read_text().splitlines()
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==plan['monitored_sha256']
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=6815744 and free>=1717986918;return mem,free
 mem,free=gate();W.mkdir();(W/'resource-gate.json').write_text(json.dumps({'mem_available_kib':mem,'free_disk_bytes':free,'cap_mib':4800,'scope':'exact original singleton r93 guarded paid adapter only'},indent=2)+'\n')
 for n in [plan['module']+'.lean',plan['type_audit']+'.lean','PLAN.json','SOURCE.sha256']:shutil.copyfile(D/n,W/n)
 B=R/'h3-dot-base-recovery/base/v';paths=':'.join(map(str,dirs));mathfull=R/'h3-dot-base-recovery/base/old/math-full';opts=['--load-dynlib='+str(B/'runtime/n.so'),'-j1','-M4800','-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000']
 def run(cmd,filename):
  gate();full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$4:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 4;exec "$@"','jdirect93-paid',str(B),str(W),paths,str(mathfull),sys.executable,str(mon),'60',*cmd]
  with (W/filename).open('x') as f:rc=subprocess.run(full,stdout=f,stderr=subprocess.STDOUT).returncode
  print(filename,'exit',rc,flush=True);return rc
 try:
  for mod in [plan['module'],plan['type_audit']]:
   s=run(['lean',*opts,'-o',mod+'.olean',mod+'.lean'],mod+'.strict.log');k='not_run'
   if s==0:k=run(['leanchecker','-v',mod],mod+'.independent.kernel')
   (W/(mod+'.status.txt')).write_text(f'strict_exit={s}\nK_exit={k}\n');assert s==0 and k==0 and f'replaying {mod}' in (W/(mod+'.independent.kernel')).read_text().splitlines()
   log=(W/(mod+'.strict.log')).read_text();rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',log);none=log.count('does not depend on any axioms');assert len(rows)+none==(W/(mod+'.lean')).read_text().count('#print axioms')==3
   assert all({x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for r in rows)
   fs=[W/(mod+s) for s in ['.lean','.olean','.strict.log','.independent.kernel','.status.txt']];(W/(mod+'.ACCEPTED.sha256')).write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in fs))
 except BaseException:
  out=W/'J13-PAID93-BLOCKED.sha256';out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));raise
 out=W/'J13-PAID93-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));print('Exact r93 paid and guarded cover ACTUAL accepted; no true FA membership or wider rank-band claim; manifest',SHA(out),flush=True)
if __name__=='__main__':main()
