#!/usr/bin/env python3
"""Exact unrun original r192 pure radial chunks only (never recheck chunk000/data/cells/prime).
Four explicit 3/3/3/4-chunk slots, independent, <=90s each. A separate final
symbolic valid aggregator is permitted only with all four actual manifest SHA pins.
No product/rank generation, chart, owner or grid proof. Stop-first per slot.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,time
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE_PIN='789bafa0f3e460f00ddf48ec454e96ed3db4eb9371846cf822d7faae2f1787ba';PACKED_PIN='f42d6fc6c6cf4ce9ededbd7a449f2c34ce2b90b6f025bd8e3f4938aeded6514a';CELL_PIN='886aef72f675f6f9ef66edb8c9189a7142e9d7245785b26d5a8503bc2f98697d';FIRST_PIN='0c6fc31de3706f0963af945db23bbbb70b63a508c6637f2f046570b0d3eb6adb';MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'
MATH={'Mathlib/Data/Fin/Tuple/Basic.olean':'ab089904241177a41e2df606ff155f67619bd177ec076552491b6ec5e939df4d'};OMEGA='280aa742e537120eb8e2f436fdc8417e2482b173262df6f88bddfbaea87c770c'
PREFIX='R5ActualR192PureRadialChunk';CHUNKS={'b1':[6,12,18],'b2':[24,30,36],'b3':[42,48,54],'b4':[60,66,72,78]};TOTAL=90
assert sorted(x for v in CHUNKS.values() for x in v)==list(range(6,81,6))
MODS={k:[PREFIX+f'{x:03d}' for x in v] for k,v in CHUNKS.items()};MODS['valid']=[PREFIX+'Valid']

def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--phase',choices=list(MODS),required=True);p.add_argument('--authorization',choices=['parent-approved-r192-one-remaining-radial-batch-only','parent-approved-r192-symbolic-radial-valid-only']);p.add_argument('--accepted-batch-pin',action='append',default=[]);p.add_argument('--plan-only',action='store_true');a=p.parse_args()
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';B=R/'h3-dot-base-recovery/base';V=R/'h3-dot-integration-verified';S=Path(__file__).resolve().parent;W=V/f'fa-r192-remaining-pure-radial-{a.phase}-2039-v1';assert not W.exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 prior=G/'r192-radial-lazy-source2039-v1';old=verify(prior/'SOURCE.sha256',SOURCE_PIN);packed=V/'fa-r192-radial-packed-pilot-2039-v1';verify(packed/'R192-RADIALPACKED-ACCEPTED.sha256',PACKED_PIN);cell=V/'fa-r192-prime-pure-cell-pilot-2039-v1';verify(cell/'R192-PRIMECELL-ACCEPTED.sha256',CELL_PIN);first=V/'fa-r192-first-six-pure-radial-pilot-2039-v1';f=verify(first/'R192-PURE-RADIAL-FIRST-SIX-ACCEPTED.sha256',FIRST_PIN)
 assert f['R5ActualR192PureRadialData2039.olean']=='c3870e96c062247c4245ea31217581ce64913d32bbf99b5e514470dd39428d0c' and f[PREFIX+'000.olean']=='9d5fb32294e2bdf41788844c491894a9defb5271e56531548fe9fdd32a4064b5'
 for n,h in MATH.items():assert SHA(B/'v/math/.lake/build/lib/lean'/n)==SHA(B/'old/math-full'/n)==h
 assert SHA(B/'v/runtime/lib/lean/Lean/Elab/Tactic/Omega.olean')==OMEGA
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 paths=[first,cell];priorpins={}
 if a.phase=='valid':
  pins=dict(z.split('=',1) for z in a.accepted_batch_pin);assert len(a.accepted_batch_pin)==len(pins)==4 and set(pins)==set(CHUNKS)
  for k,pin in sorted(pins.items()):
   d=V/f'fa-r192-remaining-pure-radial-{k}-2039-v1';mf=verify(d/'R192-REMAINING-PURE-RADIAL-ACCEPTED.sha256',pin);plan=json.loads((d/'RUN-PLAN.json').read_text());assert plan['modules']==MODS[k] and plan['phase']==k and plan['first_six_actual_manifest']==FIRST_PIN and plan['source_bundle_manifest_sha256']==SOURCE_PIN
   for m in MODS[k]:
    for t in [m,'Check'+m]:assert t+'.ACCEPTED.sha256' in mf and (d/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
   paths.append(d);priorpins[k]=pin
 else:assert not a.accepted_batch_pin
 srcs={}
 for m in MODS[a.phase]:
  for t in [m,'Check'+m]:
   n=t+'.lean';q=prior/n;assert old[n]==SHA(q);srcs[n]=q
 paths.append(B/'old/math-full')
 rec={'scope':__doc__,'phase':a.phase,'source_bundle_manifest_sha256':SOURCE_PIN,'packed_actual_manifest_sha256':PACKED_PIN,'runner_source_manifest_sha256':a.source_manifest_sha256,'primecell_actual_manifest':CELL_PIN,'first_six_actual_manifest':FIRST_PIN,'prior_batch_manifest_pins':priorpins,'modules':MODS[a.phase],'source_files':{n:SHA(q) for n,q in srcs.items()},'standard_math_pins':MATH,'omega_pin':OMEGA,'cap_mib':3350,'total_timeout_s':TOTAL}
 if a.plan_only:
  assert a.authorization is None;print(json.dumps(rec,indent=2));print('READ-ONLY PINNED SOURCE PLAN PASS, no Lean, lock or output directory');return
 assert a.authorization==('parent-approved-r192-symbolic-radial-valid-only' if a.phase=='valid' else 'parent-approved-r192-one-remaining-radial-batch-only')
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 mem,free=gate();W.mkdir()
 for n,f in srcs.items():shutil.copyfile(f,W/n)
 rec.update(mem_available_kib=mem,free_disk_bytes=free);(W/'RUN-PLAN.json').write_text(json.dumps(rec,indent=2)+'\n')
 start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=TOTAL-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-one-radial-batch',str(B/'v'),str(W),':'.join(map(str,paths)),sys.executable,str(mon),str(rem),*cmd]
  with (W/filename).open('x') as f:rc=subprocess.run(full,stdout=f,stderr=subprocess.STDOUT).returncode
  print(filename,'exit',rc,flush=True);return rc
 def audit(mod):
  l=(W/(mod+'.strict.log')).read_text();s=(W/(mod+'.lean')).read_text();assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler',l)
  rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',l);assert len(rows)+l.count('does not depend on any axioms')==s.count('#print axioms')
  assert all({x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for r in rows)
 def runmod(mod):
  s=run(['lean',*opts,'-o',mod+'.olean',mod+'.lean'],mod+'.strict.log');k='not_run'
  if s==0:audit(mod);k=run(['leanchecker','-v',mod],mod+'.independent.kernel')
  (W/(mod+'.status.txt')).write_text(f'strict_exit={s}\nK_exit={k}\n');assert s==0 and k==0 and f'replaying {mod}' in (W/(mod+'.independent.kernel')).read_text().splitlines()
  fs=[W/(mod+x) for x in ['.lean','.olean','.strict.log','.independent.kernel','.status.txt']];(W/(mod+'.ACCEPTED.sha256')).write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in fs))
 try:
  for mod in MODS[a.phase]:runmod(mod);runmod('Check'+mod)
 except BaseException:
  out=W/'R192-REMAINING-PURE-RADIAL-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));raise
 out=W/'R192-REMAINING-PURE-RADIAL-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));print('Actual exact pure radial',a.phase,'only; NOT physical chart/Part. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
