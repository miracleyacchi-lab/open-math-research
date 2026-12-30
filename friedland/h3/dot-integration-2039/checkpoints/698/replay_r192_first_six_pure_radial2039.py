#!/usr/bin/env python3
"""Strict/K/exact type/K only for the fixed original r192 pure radial data and first six rows.
Exactly five first-six literal row gates. No cell/prime/product replay, other rows, rank computations, generation, chart.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,time
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE_PIN='789bafa0f3e460f00ddf48ec454e96ed3db4eb9371846cf822d7faae2f1787ba'
PACKED_PIN='f42d6fc6c6cf4ce9ededbd7a449f2c34ce2b90b6f025bd8e3f4938aeded6514a'
MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'
CELL_PIN='886aef72f675f6f9ef66edb8c9189a7142e9d7245785b26d5a8503bc2f98697d'
CELL_PATH='fa-r192-prime-pure-cell-pilot-2039-v1'
MATH={'Mathlib/Data/Fin/Tuple/Basic.olean':'ab089904241177a41e2df606ff155f67619bd177ec076552491b6ec5e939df4d'}
OMEGA='280aa742e537120eb8e2f436fdc8417e2482b173262df6f88bddfbaea87c770c'
MODS=['R5ActualR192PureRadialData2039','R5ActualR192PureRadialChunk000']
TOTAL=90

def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def plan(a):
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';F=R/'h3-dot-fa-lead';B=R/'h3-dot-base-recovery/base';S=Path(__file__).resolve().parent;W=a.output.resolve();assert W.is_relative_to(R/'h3-dot-integration-verified') and not W.exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 prior=G/'r192-radial-lazy-source2039-v1';old=verify(prior/'SOURCE.sha256',SOURCE_PIN);P=R/'h3-dot-integration-verified/fa-r192-radial-packed-pilot-2039-v1';verify(P/'R192-RADIALPACKED-ACCEPTED.sha256',PACKED_PIN)
 cell=R/'h3-dot-integration-verified'/CELL_PATH;verify(cell/'R192-PRIMECELL-ACCEPTED.sha256',CELL_PIN)
 for n,h in MATH.items():assert SHA(B/'v/math/.lake/build/lib/lean'/n)==h and SHA(B/'old/math-full'/n)==h
 assert SHA(B/'v/runtime/lib/lean/Lean/Elab/Tactic/Omega.olean')==OMEGA
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 srcs={}
 for m in MODS:
  for t in [m,'Check'+m]:
   n=t+'.lean';f=prior/n;assert f.is_file() and old[n]==SHA(f);srcs[n]=f
 return R,F,B,W,mon,srcs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-r192-pure-radial-data-first-six-only']);p.add_argument('--plan-only',action='store_true');a=p.parse_args();R,F,B,W,mon,srcs=plan(a)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 rec={'scope':__doc__,'source_bundle_manifest_sha256':SOURCE_PIN,'packed_actual_manifest_sha256':PACKED_PIN,'runner_source_manifest_sha256':a.source_manifest_sha256,'modules':MODS,'source_files':{n:SHA(f) for n,f in srcs.items()},'accepted_pure_cell_manifest':CELL_PIN,'standard_math_pins':MATH,'omega_pin':OMEGA,'cap_mib':3350,'total_timeout_s':TOTAL}
 if a.plan_only:
  assert a.authorization is None;print(json.dumps(rec,indent=2));print('read-only source/dependency plan PASS (no Lean, no lock, no output directory)');return
 assert a.authorization=='parent-approved-r192-pure-radial-data-first-six-only'
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 mem,free=gate();W.mkdir();
 for n,f in srcs.items():shutil.copyfile(f,W/n)
 rec.update(mem_available_kib=mem,free_disk_bytes=free);(W/'RUN-PLAN.json').write_text(json.dumps(rec,indent=2)+'\n')
 # Only pure imports plus exact previously accepted pure permutation modules.
 paths=':'.join(map(str,[R/'h3-dot-integration-verified'/CELL_PATH,B/'old/math-full']));start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=TOTAL-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-first-six-pure-radial-pilot',str(B/'v'),str(W),paths,sys.executable,str(mon),str(rem),*cmd]
  with (W/filename).open('x') as f:rc=subprocess.run(full,stdout=f,stderr=subprocess.STDOUT).returncode
  print(filename,'exit',rc,flush=True);return rc
 def audit(mod):
  l=(W/(mod+'.strict.log')).read_text();s=(W/(mod+'.lean')).read_text();assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler',l)
  rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',l);assert len(rows)+l.count('does not depend on any axioms')==s.count('#print axioms')
  assert all({x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for r in rows)
 def runmod(mod):
  s=run(['lean',*opts,'-o',mod+'.olean',mod+'.lean'],mod+'.strict.log');k='not_run'
  if s==0:
   audit(mod);k=run(['leanchecker','-v',mod],mod+'.independent.kernel')
  (W/(mod+'.status.txt')).write_text(f'strict_exit={s}\nK_exit={k}\n');assert s==0 and k==0 and f'replaying {mod}' in (W/(mod+'.independent.kernel')).read_text().splitlines()
  fs=[W/(mod+x) for x in ['.lean','.olean','.strict.log','.independent.kernel','.status.txt']];(W/(mod+'.ACCEPTED.sha256')).write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in fs))
 try:
  for mod in MODS:
   runmod(mod);runmod('Check'+mod)
 except BaseException:
  out=W/'R192-PURE-RADIAL-FIRST-SIX-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));raise
 out=W/'R192-PURE-RADIAL-FIRST-SIX-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));print('Actual pure radial data plus first six exact five row gates only; NOT other rows or physical chart. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
