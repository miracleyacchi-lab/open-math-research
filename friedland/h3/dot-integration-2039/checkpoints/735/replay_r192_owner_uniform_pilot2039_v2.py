#!/usr/bin/env python3
"""SOURCE ONLY V2 exact sumEquiv explicit target dimension/API correction; until one parent-authorized r192 generic OwnerUniform wrapper.
Consumes exact accepted common chart and actual generic old providers. No literal owner data, no seed/rank/product generation, no preceding proof replay, no owner/Part/GridSpan claim.
"""
from pathlib import Path
import argparse,hashlib,json,fcntl,re,shutil,subprocess,sys,time
SHA=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
SOURCE_PIN='789bafa0f3e460f00ddf48ec454e96ed3db4eb9371846cf822d7faae2f1787ba';PACKED_PIN='f42d6fc6c6cf4ce9ededbd7a449f2c34ce2b90b6f025bd8e3f4938aeded6514a';CELL_PIN='886aef72f675f6f9ef66edb8c9189a7142e9d7245785b26d5a8503bc2f98697d';FIRST_PIN='0c6fc31de3706f0963af945db23bbbb70b63a508c6637f2f046570b0d3eb6adb';MON_PIN='30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'
PASSES={
 'FAR5ActualRadialRREFTable2039.PASS':'25fbdbd7bb3a6861cbab4970371a92d32d3d0ea2010acb49494d52bf3829fb12',
 'CheckFAR5ActualRadialRREFTable2039.PASS':'b8011188694455661a8a92e8890f8a9698d74136f5be25839e28a730d4911f93',
 'FAR5LiteralIndexCertificatesV32039.PASS':'856cf33c559ecf18e2efe9460ddb1fc5c562400812bd3c5fe51a8bfa029a0f42',
 'CheckFAR5LiteralIndexCertificatesV32039.PASS':'f2737acc3515b07fdb72bf8bd3bef0f67956c7332f131d75a3270dac01c58da6',
 'FAR5PackedActualRowIdentificationV22039.PASS':'55a77c9b6d7307c0a159a16249f5e8b71911480648f3acb22327f26d8df85754',
 'CheckFAR5PackedActualRowIdentificationV22039.PASS':'45460656fda51e57e44da4fd3a4c56a75f12b0f1ca537875ff25b68313394e77',
 'FAR5ActualMarkDataV22039.PASS':'bf200356a120a2351d4a1c1bec7e912168f57b5c9cc0c54c6a5a9b03deb9c862',
 'CheckFAR5ActualMarkDataV22039.PASS':'61b0a2cfaca9236ad77191b66d59467b0293f67d82a155be571d54e9572c5a4c',
 'FAR5PackedActualZModReadV22039.PASS':'64f9494d6a225269e0ab970671e80f71721f131993748aa6322fb0420631f9ce',
 'CheckFAR5PackedActualZModReadV22039.PASS':'b7ea0d7049621f9f780ff025ab4768ca4dbf5237cb84505a53a72e2cec9bdfa4'}
R207D='R5-r207-RadialPureSplitV4-2039';R207B='R5-r207-RadialPureBackwardFromForwardV4Source-2039'
R207_PASSES={
 R207D+'/R5ActualR207PureCellData2039.PASS':'3b8c6ed53e78d4fe7732ccfc677a9d039add91e3aa3aa6199cf0affd49d71cb3',
 R207D+'/CheckR5ActualR207PureCellData2039.PASS':'e42056efabacce122f0af2c7fd396223262c8e5768098e516ba19a7cda3f9371',
 R207D+'/R5ActualR207PureCellForwardBound2039.PASS':'1fd0d812b27b8edc3a16f935ddd142b8df48a5eb8b0c6b4c0917c60e4a94f17e',
 R207D+'/CheckR5ActualR207PureCellForwardBound2039.PASS':'c404e4f46242427662b3577cb18f863e6c2e0d342a8382b3ae9d1e5b6ccab881',
 R207D+'/R5ActualR207PureCellForwardInverse2039.PASS':'1caec78570b7379758de64309cab0a30e7b331b0f7475949693007e074d1ad7f',
 R207D+'/CheckR5ActualR207PureCellForwardInverse2039.PASS':'475c685f99fbd3e56e9ac8a8e2cfd869435cf1eea51dac5720306fc757237460',
 R207B+'/R5ActualR207PureCellBackwardFromForward2039.PASS':'3264e5d4c73ea8cb00b2c536f493cdc3844d783be740077de2cf7a640c9d0e3e',
 R207B+'/CheckR5ActualR207PureCellBackwardFromForward2039.PASS':'b0c33b4f5b5926b14b07199f60e32428716af0d3bfa15b9b2487ebc73e0a2dd4'}
V1BLOCK='31574d33a917311cb67d496f386ee0db8422db9c8ea4a8fb7cbc94e2bae1cd8f'
OWNER_SOURCE_PIN='183a8e7e0ee84a87586514f070c93e457be6b1ef333dbe9d3277043f4512fcd5'
OWNER_MAIN_PIN='87843f22d70747a64f427de6b5a0a7ab58cf6f6527788a90024e9b7af4e45619'
V2_MAIN_PIN='b4a3cfa86116f55ca192c8ef351707cbe2128d1d950f19166717e3c127ac36ed'
V1_BLOCKED_PIN='de1dc3110feed72cc8ab5c9f998c7280bcc9eaf6392d88f1d5167730b5b8e794'
CHART_PIN='f7013a77cdd807aa2832493eb53bd253110b79a724cfbe0783cd989934274423'
OWNER_PASSES={
 'FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039.PASS':'1cedd75746313940ebfad6812fedb559753f7874adaeb39dc31bc6b130b34fce',
 'CheckFAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039.PASS':'fda477c32d644592cefc9105760aa8accfc2920757ad2a38389d6e34f744b702',
 'FAR5ActualSelectedArmNatReadGenericV22039.PASS':'09297f86533e3f88eead5fa798b6b4a2c16380faf1033d2ea5ef0e5dcee09bc8',
 'CheckFAR5ActualSelectedArmNatReadGenericV22039.PASS':'ff957192b36f8dd7ee8758e037f0f2fd1257b6bf38b8269b5b4d19a924e5b002',
 'FAR5OriginalArmNatReadGeneric2039.PASS':'34d3e2af9c182c549f5b67c57c644219a5ba4e60c58a5dee883aec0f0c8bcf5e',
 'CheckFAR5OriginalArmNatReadGeneric2039.PASS':'f58fffa0ff52212c862c0f4cdb15fc774fd14998e64bd05f75f93f17a413bba2'}
OWNER_OBJECTS={'FAR5ActualArmTableDatR6MinBCMStageBlockRREFAssoc2039.olean':'b71ba82f538e4057f71eb493946aa01dd3a3cc2eab6fcf0795af4c501fec6134','FAR5ActualSelectedArmNatReadGenericV22039.olean':'132846183bc86c4bd99f5ff8371c766ff315a2efa1efce1b0fa1214e88e29424','FAR5OriginalArmNatReadGeneric2039.olean':'680f8ecaa3ae4af3f04bda5f388f32d9f2d963526d1b51bb8f0e253b06048b48'}
PREFIX='R5ActualR192PureRadialChunk';CHUNKS={'b1':[6,12,18],'b2':[24,30,36],'b3':[42,48,54],'b4':[60,66,72,78]};TOTAL=60
assert sorted(x for v in CHUNKS.values() for x in v)==list(range(6,81,6))
MODS={k:[PREFIX+f'{x:03d}' for x in v] for k,v in CHUNKS.items()};M='R5ActualR192OwnerUniform2039';T='Check'+M

def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--authorization',choices=['parent-approved-r192-owner-uniform-api-v2-only']);p.add_argument('--plan-only',action='store_true');a=p.parse_args()
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';B=R/'h3-dot-base-recovery/base';V=R/'h3-dot-integration-verified';F=R/'h3-dot-fa-lead';FB=R/'h3-dot-fb-lead';C=R/'h3-dot-fa-window';S=Path(__file__).resolve().parent;W=V/'fa-r192-owner-uniform-pilot-2039-v2';assert not W.exists();verify(S/'SOURCE.sha256',a.source_manifest_sha256)
 prior=G/'r192-radial-lazy-source2039-v1';old=verify(prior/'SOURCE.sha256',SOURCE_PIN);packed=V/'fa-r192-radial-packed-pilot-2039-v1';verify(packed/'R192-RADIALPACKED-ACCEPTED.sha256',PACKED_PIN);cell=V/'fa-r192-prime-pure-cell-pilot-2039-v1';verify(cell/'R192-PRIMECELL-ACCEPTED.sha256',CELL_PIN);first=V/'fa-r192-first-six-pure-radial-pilot-2039-v1';f=verify(first/'R192-PURE-RADIAL-FIRST-SIX-ACCEPTED.sha256',FIRST_PIN)
 assert f['R5ActualR192PureRadialData2039.olean']=='c3870e96c062247c4245ea31217581ce64913d32bbf99b5e514470dd39428d0c' and f[PREFIX+'000.olean']=='9d5fb32294e2bdf41788844c491894a9defb5271e56531548fe9fdd32a4064b5'
 for n,h in PASSES.items():verify(F/n,h)
 for n,h in R207_PASSES.items():verify(F/n,h)
 for n,h in OWNER_PASSES.items():verify(F/n,h)
 for n,h in OWNER_OBJECTS.items():assert SHA(F/n)==h
 mon=R/'h3-dot-integration-candidates/run_monitored.py';assert SHA(mon)==MON_PIN
 chart=V/'fa-r192-actual-physical-radial-join-2039-v2';cm=verify(chart/'R192-PHYSICAL-RADIAL-ACCEPTED.sha256',CHART_PIN);cp=json.loads((chart/'RUN-PLAN.json').read_text());assert cm['R5ActualR192Radial2039.olean']=='5a95bdc1364e3ea6f35ed93047cb1a7a7917df6b8060d20a113c0d301e2f0d4d' and cm['CheckR5ActualR192Radial2039.olean']=='f3862f540a7f8ccd6e9a20beb59051873e144ade049f59dd8be0bbaa8495c475'
 for t in ['R5ActualR192Radial2039','CheckR5ActualR192Radial2039']:assert cm[t+'.ACCEPTED.sha256'] and (chart/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
 assert cp['first_six_actual_manifest']==FIRST_PIN and cp['primecell_actual_manifest']==CELL_PIN and cp['packed_actual_manifest_sha256']==PACKED_PIN and cp['r207_original_cell_transitive_pass_pins']==R207_PASSES
 O=G/'r192-lazy-packed-physical-source2039-v2';osrc=verify(O/'SOURCE.sha256',OWNER_SOURCE_PIN);srcs={M+'.lean':S/(M+'.lean'),T+'.lean':S/(T+'.lean')};assert SHA(O/(M+'.lean'))==osrc[M+'.lean']==OWNER_MAIN_PIN
 assert SHA(srcs[M+'.lean'])==V2_MAIN_PIN and (O/(M+'.lean')).read_text().replace('S.sumEquiv ok','S.sumEquiv (n:=81) (u:=32) (v:=49) ok')==srcs[M+'.lean'].read_text()
 blocked=V/'fa-r192-owner-uniform-pilot-2039-v1';bm=verify(blocked/'R192-OWNER-UNIFORM-BLOCKED.sha256',V1_BLOCKED_PIN)
 assert bm[M+'.lean']==OWNER_MAIN_PIN and bm[T+'.lean']==SHA(srcs[T+'.lean']) and (blocked/(M+'.status.txt')).read_text()=='strict_exit=1\nK_exit=not_run\n' and 'IndexEmbeddingData2039.sumEquiv S ok' in (blocked/(M+'.strict.log')).read_text() and not (blocked/(M+'.olean')).exists()
 # Pin every original generic source and object previously accepted by V2 generator map.
 gp=json.loads((O/'GENERIC-PROVIDER-PINS.json').read_text())['source_and_object_pins'];assert len(gp)==108
 for n,h in gp.items():assert SHA(F/n)==h
 paths=[chart,first,cell,F/R207B,F/R207D];priorpins=cp['prior_batch_manifest_pins'];assert set(priorpins)==set(CHUNKS)
 for k,pin in sorted(priorpins.items()):
  d=V/f'fa-r192-remaining-pure-radial-{k}-2039-v1';mf=verify(d/'R192-REMAINING-PURE-RADIAL-ACCEPTED.sha256',pin);plan=json.loads((d/'RUN-PLAN.json').read_text());assert plan['modules']==MODS[k] and plan['phase']==k and plan['first_six_actual_manifest']==FIRST_PIN and plan['source_bundle_manifest_sha256']==SOURCE_PIN
  for m in MODS[k]:
   for t in [m,'Check'+m]:assert t+'.ACCEPTED.sha256' in mf and (d/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
  paths.append(d)
 valid=V/'fa-r192-remaining-pure-radial-valid-2039-v1';validpin=cp['valid_actual_manifest'];mf=verify(valid/'R192-REMAINING-PURE-RADIAL-ACCEPTED.sha256',validpin);rec0=json.loads((valid/'RUN-PLAN.json').read_text());assert rec0['phase']=='valid' and rec0['modules']==[PREFIX+'Valid'] and rec0['prior_batch_manifest_pins']==priorpins and rec0['source_bundle_manifest_sha256']==SOURCE_PIN and rec0['first_six_actual_manifest']==FIRST_PIN
 for t in [PREFIX+'Valid','Check'+PREFIX+'Valid']:assert t+'.ACCEPTED.sha256' in mf and (valid/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
 paths.extend([valid,packed,F,FB,C,B/'old/parent',B/'old/math-full'])
 rec={'scope':__doc__,'owner_source_manifest_sha256':OWNER_SOURCE_PIN,'owner_v1_blocked_manifest_sha256':V1_BLOCKED_PIN,'only_source_change':'S.sumEquiv ok → S.sumEquiv (n:=81) (u:=32) (v:=49) ok','source_bundle_manifest_sha256':SOURCE_PIN,'chart_actual_manifest_sha256':CHART_PIN,'packed_actual_manifest_sha256':PACKED_PIN,'runner_source_manifest_sha256':a.source_manifest_sha256,'primecell_actual_manifest':CELL_PIN,'first_six_actual_manifest':FIRST_PIN,'prior_batch_manifest_pins':priorpins,'valid_actual_manifest':validpin,'generic_pass_manifest_pins':PASSES,'r207_original_cell_transitive_pass_pins':R207_PASSES,'owner_provider_pass_manifest_pins':OWNER_PASSES,'owner_provider_object_pins':OWNER_OBJECTS,'original_generic_108_file_manifest_sha256':osrc['GENERIC-PROVIDER-PINS.json'],'modules':[M,T],'source_files':{n:SHA(q) for n,q in srcs.items()},'cap_mib':3350,'total_timeout_s':TOTAL}
 if a.plan_only:
  assert a.authorization is None;print(json.dumps(rec,indent=2));print('READ-ONLY ACTUAL PREREQUISITE GATE PASS no Lean/lock or owner generation');return
 assert a.authorization=='parent-approved-r192-owner-uniform-api-v2-only'
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 mem,free=gate();W.mkdir()
 for n,f in srcs.items():shutil.copyfile(f,W/n)
 rec.update(mem_available_kib=mem,free_disk_bytes=free);(W/'RUN-PLAN.json').write_text(json.dumps(rec,indent=2)+'\n')
 start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=TOTAL-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-one-owner-uniform',str(B/'v'),str(W),':'.join(map(str,paths)),sys.executable,str(mon),str(rem),*cmd]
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
  for mod in [M,T]:runmod(mod)
 except BaseException:
  out=W/'R192-OWNER-UNIFORM-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));raise
 out=W/'R192-OWNER-UNIFORM-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));print('Actual generic OwnerUniform theorem wrapper, NOT any literal owner, Part or GridSpan. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
