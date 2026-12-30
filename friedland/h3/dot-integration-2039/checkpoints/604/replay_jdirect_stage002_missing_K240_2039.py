#!/usr/bin/env python3
"""Missing independent K only, after exact Stage002 strict succeeded and K120 timed out.
No proof strict replay, original object unchanged. New distinct workdir and logs; never overwrite original.
"""
from pathlib import Path
import sys,argparse,hashlib,fcntl,re,shutil,json,subprocess
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
PIN_BLOCK='f4f593c88436c513b45bf63909982b5a13a99f8eac03d5c4372c97037e6992ed'
PIN_OBJ='1ad2bbc953d3c4fb2e9a5882ddc7cbc09ad31575c37fc1029da29b63c42d5bb5'
PIN_PREFLIGHT='d9ee43e25db6523891f0ff58a9760291e27654515f1801a573894ed71a7a39f6'
PIN_STAGE1='89b4ea29ba6c801023a6af3fba55230004f4e2516f67e5f46cba2627bc3fa965'
PIN_MON='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'

def manifest(m,pin):
 assert SHA(m)==pin; d=m.parent.resolve();ret={}
 for l in m.read_text().splitlines():
  h,n=l.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in ret and SHA(p)==h;ret[n]=h
 return ret

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--authorization',choices=['parent-approved-this-exact-missing-K240-only'],required=True);a=p.parse_args();R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';V=R/'h3-dot-integration-verified';O=V/'fa-jdirect-low-selected-stage002-2039-v1';W=V/'fa-jdirect-low-selected-stage002-K240-recovery-2039-v2';assert not W.exists()
 blocked=manifest(O/'K.BLOCKED.sha256',PIN_BLOCK);preflight=manifest(O/'PREFLIGHT-ACCEPTED.sha256',PIN_PREFLIGHT);M='SelectedActualFAJDirectLowStage0022039';obj=M+'.olean';assert blocked[obj]==PIN_OBJ and SHA(O/obj)==PIN_OBJ and (O/obj).stat().st_size==753240
 assert (O/'graft.status.txt').read_text()=='strict_exit=0\nK_exit=124\n' and (O/'K.failed-status.txt').read_text()=='exit=124\n';oldlog=(O/'selected.independent.kernel').read_text();assert re.search(r'^monitored_exit=124 elapsed_s=120\.344 peak_rss_kib=3344576(?:\s|$)',oldlog,re.M)
 txt=(O/'selected.strict.log').read_text();assert 'verified FACombo.j13\n' in txt and 'STAGE EXACT POSTCHECK expected=137 generated_extras=0\n' in txt and 'AXIOMS FACombo.j13 #[propext, Classical.choice, Quot.sound]\n' in txt and re.search(r'^monitored_exit=0(?:\s|$)',txt,re.M)
 cfg=json.loads((O/'RUN-PLAN.json').read_text());assert cfg['stage']==2 and cfg['series']=='JDirectLow' and cfg['module']==M and cfg['cap_mib']==6000 and cfg['expected_count']==137 and cfg['generated_count']==0 and cfg['root_count']==1 and cfg['nonrec_raw_identity_count']==137 and len(cfg['accepted_imports'])==3
 for x in cfg['accepted_imports']:
  d=(R/x['dir']).resolve();assert d.is_relative_to(R);records=manifest(d/x['manifest'],x['manifest_sha256']);assert (x['module']+'.olean') in records
 assert cfg['accepted_imports'][-1]['module']=='SelectedActualFAJDirectLowStage0012039' and cfg['accepted_imports'][-1]['manifest_sha256']==PIN_STAGE1
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==PIN_MON
 for rel,h in cfg['source_pins'].items():assert SHA(R/rel)==h
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7864320 and free>=1717986918;return mem,free
 mem,free=gate();W.mkdir()
 # Exact original failed artifacts stay intact. New workdir copies only the
 # already checked strict object and metadata. Preserve old log/status names
 # in explicitly marked copies WITH original manifest and receipt mapping.
 rename={'selected.independent.kernel':'K120.selected.independent.kernel','graft.status.txt':'K120.graft.status.txt','K.failed-status.txt':'K120.K.failed-status.txt'}
 for n,h in blocked.items():
  dest=W/rename.get(n,n);shutil.copyfile(O/n,dest);assert SHA(dest)==h
 shutil.copyfile(O/'K.BLOCKED.sha256',W/'K120.K.BLOCKED.sha256');assert SHA(W/'K120.K.BLOCKED.sha256')==PIN_BLOCK
 assert manifest(W/'PREFLIGHT-ACCEPTED.sha256',PIN_PREFLIGHT)==preflight and SHA(W/obj)==PIN_OBJ
 (W/'MISSING-K-RECOVERY-RECEIPT.json').write_text(json.dumps({'scope':'Stage002 old strict succeeded; only missing independent K after actual120 timeout. No strict proof replay. Exact prior object reused.','original_relative':str(O.relative_to(R)),'blocked_manifest_sha256':PIN_BLOCK,'object_sha256':PIN_OBJ,'preflight_manifest_sha256':PIN_PREFLIGHT,'old_copy_name_mapping':rename,'old_timeout_s':120,'changed_timeout_s':240,'cap_mib':6000,'mem_available_kib':mem,'free_disk_bytes':free},indent=2)+'\n')
 B=R/'h3-dot-base-recovery/base/v';projectpath=':'.join(str((R/x['dir']).resolve()) for x in reversed(cfg['accepted_imports']));mathfull=R/'h3-dot-base-recovery/base/old/math-full';gate()
 cmd=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$4:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 4;exec "$@"','jdirect-missing-K240',str(B),str(W),projectpath,str(mathfull),sys.executable,str(mon),'240','leanchecker','-v',M]
 with (W/'selected.independent.kernel').open('x') as out:rc=subprocess.run(cmd,stdout=out,stderr=subprocess.STDOUT).returncode
 (W/'graft.status.txt').write_text(f'strict_exit=0\nK_exit={rc}\n');assert SHA(W/obj)==PIN_OBJ and SHA(O/obj)==PIN_OBJ and SHA(O/'K.BLOCKED.sha256')==PIN_BLOCK
 log=(W/'selected.independent.kernel').read_text();valid=rc==0 and f'replaying {M}' in log.splitlines() and re.search(r'^monitored_exit=0(?:\s|$)',log,re.M)
 out=W/('GRAFT-STRICT-K-ACCEPTED.sha256' if valid else 'K240.BLOCKED.sha256');out.write_text(''.join(f'{SHA(x)}  {x.name}\n' for x in sorted(W.iterdir()) if x.is_file() and x!=out));print('Missing K240 only exit',rc,'manifest',SHA(out),flush=True);raise SystemExit(0 if valid else rc or 6)
if __name__=='__main__':main()
