#!/usr/bin/env python3
"""Strict/K/exact type/K only for the fixed original r192 prime and cell map.
No radial-row chunks, rank computations, certificate generation, or chart.
Forward finite checks once; backward symbolic accepted finite permutation lemma.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,time
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE_PIN='789bafa0f3e460f00ddf48ec454e96ed3db4eb9371846cf822d7faae2f1787ba'
PACKED_PIN='f42d6fc6c6cf4ce9ededbd7a449f2c34ce2b90b6f025bd8e3f4938aeded6514a'
MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'
D207='R5-r207-RadialPureSplitV4-2039'; B207='R5-r207-RadialPureBackwardFromForwardV4Source-2039'
PASSES={
 D207+'/R5ActualR207PureCellData2039.PASS':'3b8c6ed53e78d4fe7732ccfc677a9d039add91e3aa3aa6199cf0affd49d71cb3',
 D207+'/CheckR5ActualR207PureCellData2039.PASS':'e42056efabacce122f0af2c7fd396223262c8e5768098e516ba19a7cda3f9371',
 D207+'/R5ActualR207PureCellForwardBound2039.PASS':'1fd0d812b27b8edc3a16f935ddd142b8df48a5eb8b0c6b4c0917c60e4a94f17e',
 D207+'/CheckR5ActualR207PureCellForwardBound2039.PASS':'c404e4f46242427662b3577cb18f863e6c2e0d342a8382b3ae9d1e5b6ccab881',
 D207+'/R5ActualR207PureCellForwardInverse2039.PASS':'1caec78570b7379758de64309cab0a30e7b331b0f7475949693007e074d1ad7f',
 D207+'/CheckR5ActualR207PureCellForwardInverse2039.PASS':'475c685f99fbd3e56e9ac8a8e2cfd869435cf1eea51dac5720306fc757237460',
 B207+'/R5ActualR207PureCellBackwardFromForward2039.PASS':'3264e5d4c73ea8cb00b2c536f493cdc3844d783be740077de2cf7a640c9d0e3e',
 B207+'/CheckR5ActualR207PureCellBackwardFromForward2039.PASS':'b0c33b4f5b5926b14b07199f60e32428716af0d3bfa15b9b2487ebc73e0a2dd4'}
MATH={'Mathlib/Tactic/NormNum/Prime.olean':'bcff5a281e7603abaae8c3a3995c2c9a7019cfc35f6156736ebd2f276cf188c2','Mathlib/Data/Fin/Tuple/Basic.olean':'ab089904241177a41e2df606ff155f67619bd177ec076552491b6ec5e939df4d','Mathlib/Data/Fintype/Card.olean':'486710e337f319d22837c09f3e565f22b5574a8d410251560c275c89bd8c5b40','Mathlib/Data/Fintype/Basic.olean':'deb60b12448ed0da3c47558f095bb38029c96b8df1be242df3a5c1f53e509e91','Mathlib/Data/Fintype/EquivFin.olean':'0ee87166db1662cd2d24ff99d57bccdf109c20fd0f0e38c35320d71f772a7391'}
OMEGA='280aa742e537120eb8e2f436fdc8417e2482b173262df6f88bddfbaea87c770c'
MODS=['R5ActualR192'+x+'2039' for x in ('Prime','PureCellData','PureCellForwardBound','PureCellForwardInverse','PureCellBackwardFromForward')]
TOTAL=120

def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def plan(a):
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';F=R/'h3-dot-fa-lead';B=R/'h3-dot-base-recovery/base';S=Path(__file__).resolve().parent;W=a.output.resolve();assert W.is_relative_to(R/'h3-dot-integration-verified') and not W.exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 prior=G/'r192-radial-lazy-source2039-v1';old=verify(prior/'SOURCE.sha256',SOURCE_PIN);P=R/'h3-dot-integration-verified/fa-r192-radial-packed-pilot-2039-v1';verify(P/'R192-RADIALPACKED-ACCEPTED.sha256',PACKED_PIN)
 for n,h in PASSES.items():verify(F/n,h)
 for n,h in MATH.items():assert SHA(B/'v/math/.lake/build/lib/lean'/n)==h and SHA(B/'old/math-full'/n)==h
 assert SHA(B/'v/runtime/lib/lean/Lean/Elab/Tactic/Omega.olean')==OMEGA
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 srcs={}
 for m in MODS:
  for t in [m,'Check'+m]:
   n=t+'.lean';f=S/n if t=='CheckR5ActualR192PureCellData2039' else prior/n;assert f.is_file() and (f.parent==S or old[n]==SHA(f));srcs[n]=f
 return R,F,B,W,mon,srcs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-r192-prime-pure-cell-only']);p.add_argument('--plan-only',action='store_true');a=p.parse_args();R,F,B,W,mon,srcs=plan(a)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 rec={'scope':__doc__,'source_bundle_manifest_sha256':SOURCE_PIN,'packed_actual_manifest_sha256':PACKED_PIN,'runner_source_manifest_sha256':a.source_manifest_sha256,'modules':MODS,'source_files':{n:SHA(f) for n,f in srcs.items()},'accepted_inverse_provider_passes':PASSES,'standard_math_pins':MATH,'omega_pin':OMEGA,'cap_mib':3350,'total_timeout_s':TOTAL}
 if a.plan_only:
  assert a.authorization is None;print(json.dumps(rec,indent=2));print('read-only source/dependency plan PASS (no Lean, no lock, no output directory)');return
 assert a.authorization=='parent-approved-r192-prime-pure-cell-only'
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 mem,free=gate();W.mkdir();
 for n,f in srcs.items():shutil.copyfile(f,W/n)
 rec.update(mem_available_kib=mem,free_disk_bytes=free);(W/'RUN-PLAN.json').write_text(json.dumps(rec,indent=2)+'\n')
 # Only pure imports plus exact previously accepted pure permutation modules.
 paths=':'.join(map(str,[F/B207,F/D207,B/'old/math-full']));start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=TOTAL-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-prime-cell-pilot',str(B/'v'),str(W),paths,sys.executable,str(mon),str(rem),*cmd]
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
  out=W/'R192-PRIMECELL-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));raise
 out=W/'R192-PRIMECELL-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));print('Actual prime and pure exact cell forward+symbolic inverse gates only; NOT physical chart or radial rows. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
