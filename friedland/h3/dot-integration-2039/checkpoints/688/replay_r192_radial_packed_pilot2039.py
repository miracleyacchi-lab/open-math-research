#!/usr/bin/env python3
"""Exact one r192 radial packed product from audited original certificate source.
Only strict/K and explicit type/K of this object, no source/data generation,
rank computation, common radial chart, owner or other product. Stop-first.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,time
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE_PIN='789bafa0f3e460f00ddf48ec454e96ed3db4eb9371846cf822d7faae2f1787ba'; MAIN_PIN='b4a6e0fd7d017083af9d2457217c62fbd6828f4bbe9227422cfbfd45d66c251f'; MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'; M='R5Packedr192_radialRREF2039'; T='Check'+M
PASSES={'FAR5PackedRectangularProductsV42039.PASS':'eda20cdf246c6397a2efd2c69068ad1de5e4a93dc11fdc2e06e20bf31d0799fe','CheckFAR5PackedRectangularProductsV42039.PASS':'f1c2de08419ac04c3065fd24b8b7dbced59a2ee1dfb720fcd04f7084af008c6b','FAR5PackedRectLiteralV52039.PASS':'8ca765c281c2b4dc378b42b738bebe899bb64c5f700c6c251ce626793fa35ffc','CheckFAR5PackedRectLiteralV52039.PASS':'d1c5783768a4656ccd00f3020dc805aa9882f91b4ecf3a31ab456b87c069de0d'}
OTHER={'FBRadixProduct.olean':'71b7c06d044a56689101c6eaa400b41e871e84e80128858f6a7e4964216d6774','FBPackedPhysicalProduct.olean':'4163783f57780fe3580e281de658011793e004b3a1510d3fed3632b010227cfc','FBSpreadPackedDigitsV2.olean':'e85a8b914d949dee3dbde6078f7ee555e91db0cfb09b376543a0509a76cc4382'}
def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--output',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-r192-one-radial-packed-pilot-only'],required=True);a=p.parse_args();R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';F=R/'h3-dot-fa-lead';FB=R/'h3-dot-fb-lead';C=R/'h3-dot-fa-window';B=R/'h3-dot-base-recovery/base';S=Path(__file__).resolve().parent;W=a.output.resolve();assert W.is_relative_to(R/'h3-dot-integration-verified') and not W.exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 prior=G/'r192-radial-lazy-source2039-v1';verify(prior/'SOURCE.sha256',SOURCE_PIN);assert SHA(prior/(M+'.lean'))==MAIN_PIN;rec=json.loads((prior/'SOURCE-BUNDLE-PLAN.json').read_text());assert rec['products']==[{'name':'radialRREF','shape':[81,81,162],'source':M+'.lean','sha256':MAIN_PIN}] and rec['input_products_manifest_sha256']=='5c8a88bec8c0e2f678277d626a3cb09b9b3eaa364d26ffaebdf393e20bd72789'
 for n,h in PASSES.items():verify(F/n,h)
 for n,h in OTHER.items():assert SHA(FB/n)==h
 assert SHA(F/'FAR5PackedRectLiteralV52039.olean')=='2c23c3fe9a520e23e74928f6fa0c263c1a006185564bdeec639049db1a2b2335'
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 mem,free=gate();W.mkdir();shutil.copyfile(prior/(M+'.lean'),W/(M+'.lean'));shutil.copyfile(S/(T+'.lean'),W/(T+'.lean'));(W/'RUN-PLAN.json').write_text(json.dumps({'scope':'Actual one original audited fixed r192 packed radial RREF product, not physical common chart or Part. No numerical/source regeneration/rank search.','source_bundle_manifest_sha256':SOURCE_PIN,'main_source_sha256':MAIN_PIN,'type_source_sha256':SHA(S/(T+'.lean')),'pilot_source_manifest_sha256':a.source_manifest_sha256,'accepted_generic_pass_manifests':PASSES,'accepted_generic_object_pins':OTHER,'cap_mib':3350,'total_timeout_s':90,'mem_available_kib':mem,'free_disk_bytes':free},indent=2)+'\n')
 # Same native exact provider paths as earlier ACTUAL r207 radial product.
 paths=':'.join(map(str,[F,FB,C,B/'old/parent',B/'old/math-full']));start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=90-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-one-packed-pilot',str(B/'v'),str(W),paths,sys.executable,str(mon),str(rem),*cmd]
  with (W/filename).open('x') as f:rc=subprocess.run(full,stdout=f,stderr=subprocess.STDOUT).returncode
  print(filename,'exit',rc,flush=True);return rc
 def audit(mod):
  l=(W/(mod+'.strict.log')).read_text();s=(W/(mod+'.lean')).read_text();assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool|Lean\.ofReduceNat|Lean\.trustCompiler',l)
  rows=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',l);assert len(rows)+l.count('does not depend on any axioms')==s.count('#print axioms')
  assert all({x.strip() for x in r.split(',') if x.strip()}<={'propext','Classical.choice','Quot.sound'} for r in rows)
 try:
  for mod in [M,T]:
   s=run(['lean',*opts,'-o',mod+'.olean',mod+'.lean'],mod+'.strict.log');k='not_run'
   if s==0:
    audit(mod);k=run(['leanchecker','-v',mod],mod+'.independent.kernel')
   (W/(mod+'.status.txt')).write_text(f'strict_exit={s}\nK_exit={k}\n');assert s==0 and k==0 and f'replaying {mod}' in (W/(mod+'.independent.kernel')).read_text().splitlines()
   f=[W/(mod+x) for x in ['.lean','.olean','.strict.log','.independent.kernel','.status.txt']];(W/(mod+'.ACCEPTED.sha256')).write_text(''.join(f'{SHA(p)}  {p.name}\n' for p in f))
 except BaseException:
  out=W/'R192-RADIALPACKED-BLOCKED.sha256';out.write_text(''.join(f'{SHA(p)}  {p.name}\n' for p in sorted(W.iterdir()) if p.is_file() and p!=out));raise
 out=W/'R192-RADIALPACKED-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(p)}  {p.name}\n' for p in sorted(W.iterdir()) if p.is_file() and p!=out));print('Actual single integer packed radial product strict/K and type/K allowed axioms; NOT physical chart/Part. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
