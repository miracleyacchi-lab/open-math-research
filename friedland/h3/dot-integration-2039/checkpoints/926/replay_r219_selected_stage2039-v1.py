#!/usr/bin/env python3
"""SOURCE ONLY phased future exact selected stage runner. Parent authorization
per actual preflight, graft+K, then type/own-name/raw audit. Never repeats an
already strict+K checked graft merely because later independent audit failed.
"""
import argparse,fcntl,hashlib,json,re,resource,shutil,subprocess,sys
from pathlib import Path
SHA=lambda b:hashlib.sha256(b).hexdigest()
GRAFT='h3-dot-fa-graft2039/BuildSelectedFA1335Diagnostic2039.lean'
AUDIT='h3-dot-fa-graft2039/uniform-selected-stage-type-audit-source2039-v1/BuildUniformSelectedExactTypeAudit2039.lean'
PRE='h3-dot-fa-graft2039/uniform-selected-stage-type-audit-source2039-v1/PreflightUniformSelectedStage2039.lean'
RAW='h3-dot-fa-graft2039/RawFA1335DPTerminalsIdentity2039-v2.lean'
MON='h3-dot-integration-candidates/run_monitored.py'
PINS={GRAFT:'8c49a54388fcd9f9791e5c2b3ae18b29521bf97634e245ecce116ddae7e38ead',AUDIT:'e911d88a12dcd2d316af4e90d7fe1b298cb9d8f24bda7c76df37dfd53df4a369',PRE:'36e28cfa02d8d51ae2511063208ef87d2723f70c908bc78e0670b019b04a163d',RAW:'2b3e2a5c6332739ebd9122a21ac7be05c1317a5d82eef2d2c33944415f797a15',MON:'30aad2a20a07c50fd460ac54a813f2ef009b88c08e1e6b0d9a74c8a65de47a66'}

def under(base,n):
 p=(base/n).resolve();assert p.is_relative_to(base.resolve());return p

def sealed(p,h):
 b=p.read_bytes();assert SHA(b)==h,(p,'SHA');return b

def manifest_verify(p,h):
 base=p.parent.resolve();d={}
 for line in sealed(p,h).decode().splitlines():
  m=re.fullmatch(r'([0-9a-f]{64})  (.+)',line);assert m,(p,line);hh,n=m.groups();f=under(base,n);assert f!=p.resolve() and n not in d;sealed(f,hh);d[n]=hh
 return d

def manifest_write(W,n):
 p=W/n;assert not p.exists();files=sorted(x for x in W.iterdir() if x.is_file());p.write_text(''.join(f'{SHA(x.read_bytes())}  {x.name}\n' for x in files));return SHA(p.read_bytes())

def uniq(a):return list(dict.fromkeys(a))
def nonempty(p):return [x for x in p.read_text().splitlines() if x]
def status_ok(p,required):assert set(required)<=set(p.read_text().splitlines()),p
def mem():return int(re.search(r'^MemAvailable:\s+(\d+)',Path('/proc/meminfo').read_text(),re.M).group(1))
FLOOR=1717986918
CAPS={'actual-import-preflight.log':512*1024,'selected.strict.log':4*1024*1024,'selected.independent.kernel':512*1024,'selected.type.log':1024*1024,'selected.type.kernel':512*1024,'selected.raw-identity.log':512*1024}
RESERVE={'preflight':3*1024*1024,'graft':10*1024*1024,'audit':5*1024*1024}
def gate(R,cap,reserve=0):assert mem()>=(7864320 if cap==6000 else 6815744) and shutil.disk_usage(R).free>=FLOOR+reserve, 'Resource gate failed; no attempt'

def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--workspace',type=Path,required=True);p.add_argument('--phase',required=True,choices=['preflight','graft','audit']);p.add_argument('--work',type=Path,required=True);p.add_argument('--stage',type=int,required=True);p.add_argument('--series',choices=['R219'],required=True);p.add_argument('--cap-mib',type=int,choices=[4800,6000],required=True);p.add_argument('--prior-phase-manifest-sha256');p.add_argument('--inventory',type=Path);p.add_argument('--inventory-sha256');p.add_argument('--prep',type=Path);p.add_argument('--prep-sha256');p.add_argument('--prep-manifest-sha256');p.add_argument('--identity',type=Path);p.add_argument('--identity-sha256');p.add_argument('--graph',type=Path);p.add_argument('--graph-sha256');p.add_argument('--stage-source',type=Path);p.add_argument('--stage-source-manifest-sha256');p.add_argument('--prior-stages',type=Path);p.add_argument('--prior-stages-sha256');p.add_argument('--authorization',choices=['parent-approved-this-actual-phase'],required=True);a=p.parse_args()
 R=a.workspace.resolve();W=a.work.resolve();assert W.is_relative_to(R) and 1<=a.stage<=4
 for rel,h in PINS.items():sealed(under(R,rel),h)
 module=f'SelectedActualFA{a.series}Stage{a.stage:03}2039';audit=module+'ExactTypeAudit';B=R/'h3-dot-base-recovery/base/v'
 # Every phase gets the same actual prior imported stage package pins. The
 # preflight creates the exact inputs; later phases require prior manifest.
 if a.phase=='preflight':
  assert not W.exists() and all([a.inventory,a.inventory_sha256,a.prep,a.prep_sha256,a.prep_manifest_sha256,a.identity,a.identity_sha256,a.graph,a.graph_sha256,a.stage_source,a.stage_source_manifest_sha256,a.prior_stages,a.prior_stages_sha256])
  assert a.inventory_sha256=='d1b472ab6b4fd1c55a9a4b2ed250b5cdf12852ba7ef7998f6607c474a1949993' and a.prep_sha256=='b7b5235df3eb33a01e3641097bc5fe1de6668581f47b8b47954bc51b117b8e58' and a.prep_manifest_sha256=='b35ba05df4300650dd7da73513205562c80b1d470fb44302ce073234ef92ef7b'
  assert a.identity_sha256=='fb517e2acaf5c42eff1660aa5ff5b2b7f8e1536b6f13b2d7e6116f614751f0b5' and a.graph_sha256=='3f39a58a61b85c93eb100e15e470598e49495ad8b3dadc2cb70dfaac704ce145'
  assert a.stage_source_manifest_sha256==['7781bd655774260736e2b9233643f1b0ba14ae20079de467062a62ee13949656','d7c8407f0a035640cb0cabe49114fc9c0a9f27ceccf0f2004879b7e11915ffe1','56c715a8709c9d7ecd74c119e1d88356b3d23af94a06bef326b5db4402bfb47f','f0c2df6714bc98a6aecc33b39df35ccf28545f484c01ef87ed1a0da90cf3cf65'][a.stage-1]

  I=json.loads(sealed(a.inventory,a.inventory_sha256));P=json.loads(sealed(a.prep,a.prep_sha256));T=json.loads(sealed(a.identity,a.identity_sha256));graph=sealed(a.graph,a.graph_sha256).decode();assert len(I['accepted_terminal_stages'])==17 and I['accepted_terminal_names']==4144 and P['missing_count']==802 and len(P['selected'])==436
  prepm=manifest_verify(a.prep.parent/'SOURCE.sha256',a.prep_manifest_sha256);assert prepm.get(a.prep.name)==a.prep_sha256 and 'external-names.txt' in prepm
  assert T['actual_raw_reports_sha256']['raw_prep']==a.prep_sha256
  assert T['selected_raw_graph_sha256']==a.graph_sha256 and T['new_selected_count']==len(P['selected']) and P['inventory_sha256']==a.inventory_sha256
  assert not any(T[k] for k in ['reached_original_conflicts','pending_project_names','terminal_identity_mismatches','terminal_identity_pending'])
  stage=a.stage_source.resolve();sr=manifest_verify(stage/'STAGE-SOURCE.sha256',a.stage_source_manifest_sha256);required={'stage-plan.json','roots.txt','expected-new.txt','generated-extras.txt','providers.relative.sha256'};assert required<=sr.keys()
  S=json.loads((stage/'stage-plan.json').read_text());assert S['stage']==a.stage
  roots=nonempty(stage/'roots.txt');selected=nonempty(stage/'expected-new.txt');extras=nonempty(stage/'generated-extras.txt');assert len(selected)==S['selected_count'] and len(extras)==S['generated_count'] and len(set(selected+extras))==len(selected+extras)==S['normalized_unique']
  assert set(roots)<=set(selected) and set(selected)<=P['selected'].keys()
  provider_rows={};pfiles=[]
  for l in nonempty(stage/'providers.relative.sha256'):
   h,n=l.split('  ',1);q=under(R,n);sealed(q,h);provider_rows[str(q)]=h;pfiles.append(str(q))
  assert all(P['selected'][n]['provider'] in provider_rows for n in selected)
  provider_bytes=sum(Path(x).stat().st_size for x in pfiles);assert provider_bytes==S['provider_bytes']
  gmeta={}
  for line in graph.splitlines():
   f=line.split('\t')
   if f[0]=='GEN':gmeta[f[1]]={'parent':f[3],'kind':f[4]}
  assert all(n in gmeta and gmeta[n]['parent'] in selected for n in extras)
  # Exact all selected nonrec roots and generated constructors; generated
  # recursors are separately actual checked builder+type defeq, not guessed.
  original_nonrec={n:P['selected'][n]['provider'] for n in selected if P['selected'][n]['kind']!='recursor'}
  original_nonrec.update({n:P['selected'][gmeta[n]['parent']]['provider'] for n in extras if gmeta[n]['kind']!='recursor'})
  accepted=[];base_names=set(P['baseF']);stage_specs=[]
  for x in P['terminal_groups']:
   mp=a.prep.parent/x['map'];data=sealed(mp,x['map_sha256']).decode();base_names.update(l.split('\t',1)[0] for l in data.splitlines())
  # All actual accepted original F and exact stage terminal manifests.
  f=under(R,I['accepted_F_object']);sealed(f,I['accepted_F_sha256']);FMan=f.parent/'SELECTED-ACTUAL-FINITE-CORE.sha256';fh='314c11250df77e3f88e5927dafd14476d3d3b19fea0e54575822f277c1956e35';fm=manifest_verify(FMan,fh);assert fm[f.name]==I['accepted_F_sha256'];status_ok(f.parent/'selected-core.accepted-status.txt',['K_exit=0'])
  accepted.append({'dir':str(f.parent.relative_to(R)),'manifest':FMan.name,'manifest_sha256':fh,'module':f.stem,'kind':'F'})
  for x in I['accepted_terminal_stages']:
   d=under(R,x['stage_dir']);m=x['manifest'];h=x['manifest_sha256'];r=manifest_verify(d/m,h);assert x['object'] in r and r[x['object']]==x['object_sha256'];status_ok(d/'stage.status.txt',['strict_exit=0','K_exit=0']);accepted.append({'dir':str(d.relative_to(R)),'manifest':m,'manifest_sha256':h,'module':Path(x['object']).stem,'kind':'terminal'})
  prior=json.loads(sealed(a.prior_stages,a.prior_stages_sha256));assert len(prior)==a.stage-1
  for i,x in enumerate(prior,1):
   d=under(R,x['dir']);expected_module=f'SelectedActualFA{a.series}Stage{i:03}2039';assert x['module']==expected_module;verified=manifest_verify(d/x['manifest'],x['manifest_sha256']);assert expected_module+'.olean' in verified and {'expected-new.txt','generated-extras.txt','stage.status.txt'}<=verified.keys();status_ok(d/'stage.status.txt',['strict_exit=0','K_exit=0','exact_type_exit=0','exact_type_K_exit=0','raw_identity_exit=0'])
   old=set(nonempty(d/'expected-new.txt')+nonempty(d/'generated-extras.txt'));assert not old&base_names and not old&set(selected+extras);base_names|=old;accepted.append({**x,'kind':'uniform'})
  assert len(base_names&set(selected+extras))==0
  imports=uniq([x['module'] for x in accepted]+I['standard_direct_names']);external=nonempty(a.prep.parent/'external-names.txt');assert len(external)==P['missing_count']
  # Output exact phase preflight metadata ONLY after resource and lock.
  config={'stage':a.stage,'series':a.series,'module':module,'audit':audit,'cap_mib':a.cap_mib,'accepted_imports':accepted,'stage_source_manifest_sha256':a.stage_source_manifest_sha256,'inventory_sha256':a.inventory_sha256,'prep_sha256':a.prep_sha256,'prep_manifest_sha256':a.prep_manifest_sha256,'identity_sha256':a.identity_sha256,'graph_sha256':a.graph_sha256,'expected_count':len(selected),'generated_count':len(extras),'root_count':len(roots),'nonrec_raw_identity_count':len(original_nonrec),'provider_bytes':provider_bytes,'source_pins':PINS}
 else:
  assert W.exists() and a.prior_phase_manifest_sha256
  oldman='PREFLIGHT-ACCEPTED.sha256' if a.phase=='graft' else 'GRAFT-STRICT-K-ACCEPTED.sha256';old=manifest_verify(W/oldman,a.prior_phase_manifest_sha256)
  config=json.loads((W/'RUN-PLAN.json').read_text());assert config['stage']==a.stage and config['series']==a.series and config['module']==module and config['audit']==audit and config['cap_mib']==a.cap_mib
  accepted=config['accepted_imports'];assert config['source_pins']==PINS
  # Never repeat if corresponding stage phase has started or succeeded.
  assert not (W/('selected.strict.log' if a.phase=='graft' else 'selected.type.log')).exists()
  if a.phase=='audit':status_ok(W/'graft.status.txt',['strict_exit=0','K_exit=0'])
 for x in accepted:
  d=under(R,x['dir']);manifest_verify(d/x['manifest'],x['manifest_sha256']);assert (d/(x['module']+'.olean')).is_file()
 lock=open(R/'h3-dot-lean.lock','a');fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB);gate(R,a.cap_mib,RESERVE[a.phase])
 if a.phase=='preflight':
  W.mkdir(parents=True);(W/'RUN-PLAN.json').write_text(json.dumps(config,indent=2)+'\n')
  for n,arr in [('imports.txt',imports),('external-names.txt',external),('expected-new.txt',selected),('generated-extras.txt',extras),('prior-base-names.txt',sorted(base_names)),('roots.txt',roots),('providers.absolute.txt',pfiles)]:
   (W/n).write_text(''.join(x+'\n' for x in arr))
  (W/'providers.relative.sha256').write_text(''.join(f'{provider_rows[q]}  {Path(q).relative_to(R)}\n' for q in pfiles))
  (W/'roots.original.tsv').write_text(''.join(f'{n}\t{P["selected"][n]["provider"]}\n' for n in roots))
  (W/'nonrec.original.tsv').write_text(''.join(f'{n}\t{original_nonrec[n]}\n' for n in sorted(original_nonrec)))
  (W/'stage-plan.json').write_bytes((stage/'stage-plan.json').read_bytes())
 for l in nonempty(W/'providers.relative.sha256'):
  h,n=l.split('  ',1);sealed(under(R,n),h)
 projectpath=':'.join(str(under(R,x['dir'])) for x in reversed(accepted));mathfull=R/'h3-dot-base-recovery/base/old/math-full';monitor=R/MON;opts=['--load-dynlib='+str(B/'runtime/n.so'),'-j1','-M'+str(a.cap_mib),'-DwarningAsError=true','-Ddebug.skipKernelTC=false','-Dexponentiation.threshold=32000000']
 def run(label,cmd,timeout):
  cap=CAPS[label]; gate(R,a.cap_mib,2*cap+1024*1024);log=W/label
  def limit_output():
   _,hard=resource.getrlimit(resource.RLIMIT_FSIZE)
   assert hard==resource.RLIM_INFINITY or hard>=cap
   resource.setrlimit(resource.RLIMIT_FSIZE,(cap,cap))

  cc=['bash','-c','cd "$1";source env65.sh;export LEAN_PATH="$2:$3:$4:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0;cd "$2";ulimit -s 262144;shift 4;exec "$@"','uniform-selected',str(B),str(W),projectpath,str(mathfull),sys.executable,str(monitor),str(timeout),*cmd]
  with log.open('x') as out:rc=subprocess.run(cc,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limit_output).returncode
  assert log.stat().st_size<=cap and shutil.disk_usage(R).free>=FLOOR
  print(label,'exit',rc,flush=True);return rc
 def fail(label,rc):
  (W/(label+'.failed-status.txt')).write_text(f'exit={rc}\n');manifest_write(W,label+'.BLOCKED.sha256');raise SystemExit(rc or 6)
 if a.phase=='preflight':
  rc=run('actual-import-preflight.log',['lean',*opts,'--run',str(R/PRE),*[str(W/n) for n in ['imports.txt','external-names.txt','expected-new.txt','generated-extras.txt','prior-base-names.txt']]],45)
  if rc or 'ACTUAL_IMPORTED_PREFLIGHT_PASS' not in (W/'actual-import-preflight.log').read_text():fail('preflight',rc)
  (W/'preflight.status.txt').write_text('import_preflight_exit=0\n');print('PREFLIGHT-ACCEPTED',manifest_write(W,'PREFLIGHT-ACCEPTED.sha256'));return
 if a.phase=='graft':
  rc=run('selected.strict.log',['lean',*opts,'--run',str(R/GRAFT),module,*[str(W/n) for n in ['roots.txt','providers.absolute.txt','imports.txt','external-names.txt','expected-new.txt','generated-extras.txt']]],180)
  if rc:fail('strict',rc)
  txt=(W/'selected.strict.log').read_text();assert f"STAGE EXACT POSTCHECK expected={config['expected_count']} generated_extras={config['generated_count']}" in txt and (W/(module+'.olean')).is_file()
  k=run('selected.independent.kernel',['leanchecker','-v',module],240)
  (W/'graft.status.txt').write_text(f'strict_exit=0\nK_exit={k}\n')
  if k:fail('K',k)
  assert f'replaying {module}' in (W/'selected.independent.kernel').read_text().splitlines()
  print('GRAFT-STRICT-K-ACCEPTED',manifest_write(W,'GRAFT-STRICT-K-ACCEPTED.sha256'));return
 if a.phase=='audit':
  t=run('selected.type.log',['lean',*opts,'--run',str(R/AUDIT),module,audit,str(W/(module+'.olean')),*[str(W/n) for n in ['roots.txt','roots.original.tsv','expected-new.txt','generated-extras.txt']]],60)
  if t:fail('exact-type',t)
  ta=(W/'selected.type.log').read_text();assert f"EXACT SERIALIZED OWN NAME SET PASS {config['expected_count']+config['generated_count']}" in ta and f"EXACT TYPE AUDIT ROOTS {config['root_count']}" in ta
  tk=run('selected.type.kernel',['leanchecker','-v',audit],120)
  if tk:fail('type-K',tk)
  assert f'replaying {audit}' in (W/'selected.type.kernel').read_text().splitlines()
  if config['nonrec_raw_identity_count']:
   raw=run('selected.raw-identity.log',['lean','-j1','-M1536','--run',str(R/RAW),str(W/'nonrec.original.tsv'),str(W/(module+'.olean'))],45)
   if raw:fail('raw-identity',raw)
   assert f"COMPARE_TOTAL\t{config['nonrec_raw_identity_count']}\tmismatches=0" in (W/'selected.raw-identity.log').read_text().splitlines()
  else:(W/'selected.raw-identity.log').write_text('No nonrec names; exact generated recursor/family postcheck in actual builder/type audit.\n')
  (W/'stage.status.txt').write_text('strict_exit=0\nK_exit=0\nexact_type_exit=0\nexact_type_K_exit=0\nraw_identity_exit=0\n')
  print('UNIFORM-STAGE-ACCEPTED',manifest_write(W,'UNIFORM-STAGE-ACCEPTED.sha256'))
if __name__=='__main__':main()
