#!/usr/bin/env python3
"""Recover the exact R3 raw bytes lost at the publisher assertion.
Do not rerun independent K or old accepted type/axiom proofs when the exact
raw SHA matches the actual previous accepted identity."""
import datetime,hashlib,importlib.util,json,os,shutil,sys,tarfile
from pathlib import Path
W=Path.cwd();I=W/'input';O=W/'objects';N=W/'new';L=W/'logs';R=W/'recovered'
def load(name,path):
 spec=importlib.util.spec_from_file_location(name,path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
prior=load('prior_actual_finite_R3',I/'verify-actual-prior-native-grid-acceptance-recovery-dec28.py')
oldlog=I/'actual-prior-run52302167375-job161751481377-exact-provider-log.txt'
axes=prior.verify_prior_log(oldlog.read_bytes())
G=load('actual_original_r3_driver',I/'run-actual-common-anchor-grids-dec28.py')
assert G.hf(I/G.GEN)==prior.GEN_SHA
assert G.P['actual_root_sha256']==prior.ROOTS
assert G.P['native_count']==6153 and G.P['standard_facets']==29238
assert len(sys.argv)==2 and sys.argv[1]=='proof'
assert '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in (L/'fixed-runtime-mathlib-pins.log').read_text()
N.mkdir();R.mkdir()
G.accepted_donors()
# Identical already accepted generator/terms. The stock kernel necessarily
# checks materialized terms while rebuilding a lost object, but no separate
# independent K or prior type/axiom audit is recalculated.
genok=G.phase('reconstruction-only-stock-kernel-one-native-import',[str(G.B/'lean'),'-j1','-M11800','-DwarningAsError=true','-Ddebug.skipKernelTC=false','--run',str(I/G.GEN),str(I/'donor-paths.txt'),str(N)],2200,True)
tag='reconstruction-only-stock-kernel-one-native-import'
glog=(L/(tag+'.log')).read_text()
success=(N/'successful-doCheck-stages.txt')
assert success.is_file(),'no previously accepted raw reconstructed'
stages=success.read_text().splitlines()
assert glog.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_START')==1
assert glog.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_DONE')==1
stage_dir=Path(os.environ['H3_ACTUAL_COMMON_GRID_PUBLISH_STAGE_DIR'])
assert stage_dir==Path(os.environ['RUNNER_TEMP'])/'h3-fbfc-common-latest267-recovered-grid-stage-dec28'
stage_dir.mkdir(exist_ok=False);index=[]
candidate_dir=Path(os.environ["RUNNER_TEMP"])/"h3-fbfc-common-latest267-unaccepted-recovery-candidates-dec28"
candidate_index=[]
for label,v in prior.STAGES.items():
 mod=v['module'];q=N/(mod+'.olean')
 if mod not in stages or not q.is_file():
  print('OLD_ACCEPTED_RAW_NOT_RECONSTRUCTED_NO_NEW_CLAIM',label,flush=True);continue
 actual=G.hf(q)
 if actual!=v['raw']:
  print('RECONSTRUCTED_RAW_SHA_DIFFERENT_NO_PRIOR_K_CLAIM',label,actual,v['raw'],flush=True)
  # Explicitly unaccepted diagnostic fallback only. Never put these into
  # the exact accepted publisher path; any mismatch stops that publisher.
  candidate_dir.mkdir(exist_ok=True)
  leaf=R/('UNACCEPTED-'+label);leaf.mkdir()
  for f in [q,L/(tag+'.log'),L/(tag+'.json'),I/G.GEN,oldlog]:
   shutil.copyfile(f,leaf/f.name)
  (leaf/'UNACCEPTED.txt').write_text(f'UNACCEPTED candidate: {label} {mod}\nexpected prior K-accepted raw SHA {v["raw"]}\nactual reconstruction raw SHA {actual}\nNo independent K on different raw, no official use.\n')
  (leaf/'SHA256SUMS').write_text(''.join(f'{G.hf(f)}  {f.name}\n' for f in sorted(leaf.iterdir()) if f.name!='SHA256SUMS'))
  a=candidate_dir/f'H3-UNACCEPTED-Recovery-Raw-SHA-Mismatch-{label}-Dec28.tar.xz'
  with tarfile.open(a,'x:xz') as tf:
   for f in sorted(leaf.iterdir()):tf.add(f,arcname=f.name)
  candidate_index.append({'label':label,'archive':a.name,'bytes':a.stat().st_size,'sha256':G.hf(a),'actual_raw':actual,'expected_prior_raw':v['raw'],'accepted':False})
  assert sum(x['bytes'] for x in candidate_index)<=16*1024*1024
  (candidate_dir/'candidate-index.json').write_text(json.dumps(candidate_index,indent=2)+'\n')
  continue
 assert f'ACTUAL_CUMULATIVE_STAGE_RAW_WRITTEN {mod} ' in glog
 assert f'ACTUAL_STAGE_ROOTS_STANDARD3 {mod} ' in glog
 print('EXACT_PREVIOUSLY_ACCEPTED_RAW_RECONSTRUCTED_BYTE_IDENTICAL',label,mod,actual,flush=True)
 leaf=R/label;leaf.mkdir()
 files=[q,I/G.GEN,I/'exact-native-provider-plan.json.gz',I/'exact-prior-accepted-grid-donor-pins.json',I/'exact-physical-closure-metadata.json',I/'original-native-exact-four-facets-pins.json',
        I/'verify-actual-prior-native-grid-acceptance-recovery-dec28.py',oldlog,N/'successful-doCheck-stages.txt',
        L/'actual-donor-readback.json',L/'actual-native-restore.log',L/'actual-standard-facet-restore.log',L/'actual-original-four-native-facets.log',L/'fixed-runtime-mathlib-pins.log',L/'actual-mathlib-cache.sha256',
        L/(tag+'.log'),L/(tag+'.json')]
 for f in files:shutil.copyfile(f,leaf/f.name)
 receipt={'stage':label,'module':mod,'raw_sha256':actual,'raw_bytes':q.stat().st_size,'prior_actual_run':prior.PRIOR_RUN,'prior_actual_job':prior.PRIOR_JOB,'prior_actual_log_sha256':prior.PRIOR_LOG_SHA,
          'prior_actual_source_commit':prior.PRIOR_SOURCE,'prior_actual_script_sha256':prior.PRIOR_SCRIPT,'prior_accepted_raw_sha256':v['raw'],'prior_accepted_archive_sha256':v['old_archive_sha'],'prior_accepted_archive_bytes':v['old_archive_bytes'],
          'prior_actual_exact_type_count':v['count'],'prior_actual_standard3':axes[label],'prior_actual_independent_K_cumulative_module':prior.STAGES['Broad']['module'],'prior_actual_independent_K_cumulative_raw_sha256':prior.STAGES['Broad']['raw'],
          'prior_actual_subset_constant_count':v['subset'],'restored_raw_byte_identical':True,'prior_independent_K_transferred_by_exact_raw_sha_identity':True,'independent_K_recomputed':False,
          'prior_exact_type_recomputed':False,'old_source_recompiled':0,'reconstructed_stock_kernel_doCheck_true':True,'native_parent_sha256':prior.ROOTS,
          'native_parent_count':6153,'standard_fixed_count':4873,'standard_fixed_facets':29238,'new_outer_archive_is_recovery_receipt_not_old_archive':True,
          'official_root_changed':False,'cut_count_changed':False,'nine_input_count_changed':False,'reconstruction_source_commit':os.environ['CAPSULE_COMMIT'],'reconstruction_script_sha256':os.environ['CAPSULE_SHA'],'actual_reconstruction_process_success':genok}
 (leaf/'receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
 (leaf/'SHA256SUMS').write_text(''.join(f'{G.hf(f)}  {f.name}\n' for f in sorted(leaf.iterdir()) if f.name!='SHA256SUMS'))
 arc=stage_dir/f'H3-FBFC-Recovered-Previously-K-Accepted-Native-{label}-Exact-Raw-Run52302167375-Dec28.tar.xz'
 with tarfile.open(arc,'x:xz') as tf:
  for f in sorted(leaf.iterdir()):tf.add(f,arcname=f.name)
 n=arc.stat().st_size;sha=G.hf(arc)
 assert n>0
 index.append({'label':label,'archive':arc.name,'bytes':n,'sha256':sha,'module':mod,'raw_sha256':actual})
 assert sum(v['bytes'] for v in index)<=64*1024*1024
 (stage_dir/'actual-proof-ready.tsv').write_text(''.join(f"{v['archive']}\t{v['bytes']}\t{v['sha256']}\t{v['module']}\t{v['raw_sha256']}\n" for v in index))
 (stage_dir/'actual-grid-stage-index.json').write_text(json.dumps(index,indent=2)+'\n')
 print('RECOVERY_ONLY_ACTUAL_PRIOR_ACCEPTED_RAW_CUSTODY_STAGE',label,mod,actual,n,sha,flush=True)
if candidate_index:
 print('UNACCEPTED_RECONSTRUCTION_CANDIDATE_ARTIFACT_ONLY; STOP_ACCEPTED_PUBLISHER',len(candidate_index),flush=True)
assert index or candidate_index,'no exact previous raw reconstructed or candidate; no claim or publication'
print('RECOVERY_ONLY_ACTUAL_RAW_RECONSTRUCTIONS',len(index),'of 3; old K evidence reused only for exact raw, no new mathematical acceptance',flush=True)
