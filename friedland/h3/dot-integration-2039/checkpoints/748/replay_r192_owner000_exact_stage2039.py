#!/usr/bin/env python3
"""SOURCE ONLY exact original r192 owner000 dedicated-only stage runner.
Each packed product has its own authorization/slot. Pure data+Fin6/2
literal row chunks in bounded groups, then exact symbolic valid and true
physical owner join. No regeneration/elimination or prior proof replay.
Never claim actual Part or GridSpan from owner000 alone.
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
OWNER000_SOURCE_PIN='8917ef1bcdb25748f13b47c2538e0851dc4d91e2bfbf75c4e295f1669e4438bb'
UNIFORM_PIN='91130110c5bfe11e6f67158427f40de61e47cb8c40c21f48466e31a2529bfe0e'
PACKED_PASSES={'FAR5PackedRectangularProductsV42039.PASS':'eda20cdf246c6397a2efd2c69068ad1de5e4a93dc11fdc2e06e20bf31d0799fe','CheckFAR5PackedRectangularProductsV42039.PASS':'f1c2de08419ac04c3065fd24b8b7dbced59a2ee1dfb720fcd04f7084af008c6b','FAR5PackedRectLiteralV52039.PASS':'8ca765c281c2b4dc378b42b738bebe899bb64c5f700c6c251ce626793fa35ffc','CheckFAR5PackedRectLiteralV52039.PASS':'d1c5783768a4656ccd00f3020dc805aa9882f91b4ecf3a31ab456b87c069de0d'}
FB_OBJECTS={'FBRadixProduct.olean':'71b7c06d044a56689101c6eaa400b41e871e84e80128858f6a7e4964216d6774','FBPackedPhysicalProduct.olean':'4163783f57780fe3580e281de658011793e004b3a1510d3fed3632b010227cfc','FBSpreadPackedDigitsV2.olean':'e85a8b914d949dee3dbde6078f7ee555e91db0cfb09b376543a0509a76cc4382'}
PR0='R5ActualR192Owner000PureChunk'
STAGES={'projected':['R5Packedr192_owner000Projected2039'],'rref':['R5Packedr192_owner000RREF2039'],'pure-b1':['R5ActualR192Owner000PureData2039']+[PR0+f'{i:03d}' for i in [0,6,12]],'pure-b2':[PR0+f'{i:03d}' for i in [18,24,30]],'pure-valid':[PR0+'Valid'],'join':['R5ActualR192Owner0002039']}
DEPS={'projected':set(),'rref':set(),'pure-b1':set(),'pure-b2':{'pure-b1'},'pure-valid':{'pure-b1','pure-b2'},'join':{'projected','rref','pure-b1','pure-b2','pure-valid'}}
LIMITS={'projected':60,'rref':60,'pure-b1':90,'pure-b2':90,'pure-valid':60,'join':60}
NEW_CHECKS={'CheckR5Packedr192_owner000Projected2039.lean','CheckR5Packedr192_owner000RREF2039.lean','CheckR5ActualR192Owner0002039.lean'}
PREFIX='R5ActualR192PureRadialChunk';CHUNKS={'b1':[6,12,18],'b2':[24,30,36],'b3':[42,48,54],'b4':[60,66,72,78]};TOTAL=60
assert sorted(x for v in CHUNKS.values() for x in v)==list(range(6,81,6))
MODS={k:[PREFIX+f'{x:03d}' for x in v] for k,v in CHUNKS.items()};M='R5ActualR192OwnerUniform2039';T='Check'+M

def verify(m,pin):
 assert SHA(m)==pin;d=m.parent.resolve();rs={}
 for line in m.read_text().splitlines():
  h,n=line.split('  ',1);p=(d/n).resolve();assert p.is_relative_to(d) and p!=m.resolve() and n not in rs and SHA(p)==h;rs[n]=h
 return rs

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--source-manifest-sha256',required=True);p.add_argument('--phase',choices=list(STAGES),required=True);p.add_argument('--authorization',choices=['parent-approved-r192-owner000-one-exact-stage-only']);p.add_argument('--accepted-stage-pin',action='append',default=[]);p.add_argument('--plan-only',action='store_true');a=p.parse_args()
 R=a.workspace.resolve();G=R/'h3-dot-fa-graft2039';B=R/'h3-dot-base-recovery/base';V=R/'h3-dot-integration-verified';F=R/'h3-dot-fa-lead';FB=R/'h3-dot-fb-lead';C=R/'h3-dot-fa-window';S=Path(__file__).resolve().parent;W=V/f'fa-r192-owner000-{a.phase}-2039-v1';assert not W.exists();sourcecheck=verify(S/'SOURCE.sha256',a.source_manifest_sha256)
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
 O=G/'r192-lazy-packed-physical-source2039-v2';osrc=verify(O/'SOURCE.sha256',OWNER_SOURCE_PIN)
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
 U=V/'fa-r192-owner-uniform-pilot-2039-v2';um=verify(U/'R192-OWNER-UNIFORM-ACCEPTED.sha256',UNIFORM_PIN);uplan=json.loads((U/'RUN-PLAN.json').read_text());assert um['R5ActualR192OwnerUniform2039.olean']=='67c2341c172370d48d6a6c3f8e0c27990b7adfdb514920fb4cf701cd1f06c4da' and um['CheckR5ActualR192OwnerUniform2039.olean']=='c59872627ac139a47a0bac1106a19e0b2ff7dcaf991f9144e83e2fe5aa33dad2' and uplan['chart_actual_manifest_sha256']==CHART_PIN and uplan['prior_batch_manifest_pins']==priorpins and uplan['valid_actual_manifest']==validpin
 for t in ['R5ActualR192OwnerUniform2039','CheckR5ActualR192OwnerUniform2039']:assert t+'.ACCEPTED.sha256' in um and (U/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
 for n,h in PACKED_PASSES.items():verify(F/n,h)
 for n,h in FB_OBJECTS.items():assert SHA(FB/n)==h
 assert SHA(F/'FAR5PackedRectLiteralV52039.olean')=='2c23c3fe9a520e23e74928f6fa0c263c1a006185564bdeec639049db1a2b2335'
 owner=G/'r192-owner000-lazy-source2039-v2';original=verify(owner/'SOURCE.sha256',OWNER000_SOURCE_PIN);orec=json.loads((owner/'SOURCE-BUNDLE-PLAN.json').read_text());assert orec['phase']=='owner' and orec['report']['owner']==0 and orec['report']['shared_needed'] is False and orec['input_raw_sha256']=='803ef9b75bc7b3f6d6c312b2fe09c12827ada7e46f4e8a93a4fa5b8d238f685f' and orec['input_products_manifest_sha256']=='5c8a88bec8c0e2f678277d626a3cb09b9b3eaa364d26ffaebdf393e20bd72789'
 assert [(x['name'],x['shape']) for x in orec['products']]==[('owner000Projected',[32,162,81]),('owner000RREF',[32,32,81])]
 srcs={}
 for m in STAGES[a.phase]:
  for t in [m,'Check'+m]:
   n=t+'.lean';q=(S/n if n in NEW_CHECKS else owner/n);assert SHA(q)==(sourcecheck[n] if n in NEW_CHECKS else original[n]);srcs[n]=q
 req=DEPS[a.phase];pins=dict(z.split('=',1) for z in a.accepted_stage_pin);assert len(pins)==len(a.accepted_stage_pin) and set(pins)<=req
 total=LIMITS[a.phase]
 if a.plan_only and set(pins)!=req:
  assert a.authorization is None and not pins;print(json.dumps({'scope':__doc__,'phase':a.phase,'source_files':{n:SHA(q) for n,q in srcs.items()},'future_required_stage_pins':sorted(req),'current_uniform_manifest':UNIFORM_PIN,'original_owner000_source_manifest':OWNER000_SOURCE_PIN,'total_timeout_s':total},indent=2));print('SOURCE PLAN ONLY PASS, future stage gates intentionally pending; no Lean/lock');return
 assert set(pins)==req
 stagepaths=[]
 for k,pin in sorted(pins.items()):
  d=V/f'fa-r192-owner000-{k}-2039-v1';mf=verify(d/'R192-OWNER000-STAGE-ACCEPTED.sha256',pin);stagep=json.loads((d/'RUN-PLAN.json').read_text());assert stagep['phase']==k and stagep['modules']==STAGES[k] and stagep['owner000_source_manifest_sha256']==OWNER000_SOURCE_PIN and stagep['uniform_actual_manifest_sha256']==UNIFORM_PIN
  for m in STAGES[k]:
   for t in [m,'Check'+m]:assert t+'.ACCEPTED.sha256' in mf and (d/(t+'.status.txt')).read_text()=='strict_exit=0\nK_exit=0\n'
  assert all(pins.get(kk)==vv for kk,vv in stagep['prior_stage_manifest_pins'].items());stagepaths.append(d)
 # Each phase uses only necessary prior module roots; full import graph only for final physical join.
 if a.phase in ('projected','rref'):paths=[F,FB,C,B/'old/parent',B/'old/math-full']
 elif a.phase in ('pure-b1','pure-b2','pure-valid'):paths=[*stagepaths,first,cell,F,B/'old/math-full']
 else:paths=[*stagepaths,U,*paths]
 rec={'scope':__doc__,'phase':a.phase,'owner000_source_manifest_sha256':OWNER000_SOURCE_PIN,'owner_uniform_source_manifest_sha256':OWNER_SOURCE_PIN,'uniform_actual_manifest_sha256':UNIFORM_PIN,'chart_actual_manifest_sha256':CHART_PIN,'packed_actual_manifest_sha256':PACKED_PIN,'runner_source_manifest_sha256':a.source_manifest_sha256,'primecell_actual_manifest':CELL_PIN,'first_six_actual_manifest':FIRST_PIN,'prior_batch_manifest_pins':priorpins,'valid_actual_manifest':validpin,'prior_stage_manifest_pins':pins,'generic_pass_manifest_pins':PASSES,'r207_original_cell_transitive_pass_pins':R207_PASSES,'owner_provider_pass_manifest_pins':OWNER_PASSES,'owner_provider_object_pins':OWNER_OBJECTS,'packed_generic_pass_manifest_pins':PACKED_PASSES,'packed_fb_object_pins':FB_OBJECTS,'original_generic_108_file_manifest_sha256':osrc['GENERIC-PROVIDER-PINS.json'],'modules':STAGES[a.phase],'source_files':{n:SHA(q) for n,q in srcs.items()},'cap_mib':3350,'total_timeout_s':total}
 if a.plan_only:
  assert a.authorization is None;print(json.dumps(rec,indent=2));print('READ-ONLY ACTUAL PREREQUISITE GATE PASS no Lean/lock or owner generation');return
 assert a.authorization=='parent-approved-r192-owner000-one-exact-stage-only'
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 def gate():
  mem=int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1));free=shutil.disk_usage(R).free;assert mem>=7500000 and free>=1717986918+8*1024*1024;return mem,free
 mem,free=gate();W.mkdir()
 for n,f in srcs.items():shutil.copyfile(f,W/n)
 rec.update(mem_available_kib=mem,free_disk_bytes=free);(W/'RUN-PLAN.json').write_text(json.dumps(rec,indent=2)+'\n')
 start=time.monotonic();opts=['--load-dynlib='+str(B/'v/runtime/n.so'),'-j1','-M3350','-DwarningAsError=true','-Ddebug.skipKernelTC=false']
 def run(cmd,filename):
  gate();rem=total-(time.monotonic()-start);assert rem>0
  full=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 3;exec "$@"','r192-owner000-one-stage',str(B/'v'),str(W),':'.join(map(str,paths)),sys.executable,str(mon),str(rem),*cmd]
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
  for mod in STAGES[a.phase]:runmod(mod);runmod('Check'+mod)
 except BaseException:
  out=W/'R192-OWNER000-STAGE-BLOCKED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));raise
 out=W/'R192-OWNER000-STAGE-ACCEPTED.sha256';out.write_text(''.join(f'{SHA(f)}  {f.name}\n' for f in sorted(W.iterdir()) if f.is_file() and f!=out));print('Actual exact r192 owner000 stage',a.phase,'only; NOT Part/GridSpan. Manifest',SHA(out),flush=True)
if __name__=='__main__':main()
