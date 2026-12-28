#!/usr/bin/env python3
"""One-time immutable custody of reconstructed prior exact accepted raw.
No new acceptance on SHA mismatch, no new K replay, no force or PR."""
import base64,hashlib,importlib.util,io,json,os,re,tarfile,time,urllib.error,urllib.parse,urllib.request
from pathlib import Path
REPO='miracleyacchi-lab/open-math-research'
BRANCH='research/rect-h3-global-lean-plan-20261219'
PREFIX=('Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
        'Continuation-2135-1223/CI-REMOTE/Returns/FBFC-Actual-Common-Latest267-Three-Original-Physical-Grids-Dec28R2/')
H=lambda b:hashlib.sha256(b).hexdigest()
def load_prior(path):
 assert H(path.read_bytes())=='b131d7d33e459ec456ec803998cb410b66134b6a941ed4cea254481a1b11bcda'
 spec=importlib.util.spec_from_file_location('actual_prior_R3',path);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m
prior=load_prior(Path(__file__).with_name('verify-actual-prior-native-grid-acceptance-recovery-dec28.py'))
SCRIPT='963305ac93fe6c02f6a2aefd8f758c5dd332a26cc5f85f2520fd15f241f38a5c'
GEN='ActualCommonAnchorGridSingleImportDec28.lean'
PLAN_SHA='adfbce40e32be179877d7badcfc45a8aee867956d8535176bcc8823e4c50d36c'
DONOR_SHA='141f7676cc1dab60a2fad63033020d58bb091fecd63dda1b201ea76de8649fac'
LOG='actual-prior-run52302167375-job161751481377-exact-provider-log.txt'
TAG='reconstruction-only-stock-kernel-one-native-import'
CAP=13183593
MAX_TOTAL=64*1024*1024
PART=750000
def gitsha(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def jbytes(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def archive_members(data):
 with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as t:
  ns=[m.name for m in t.getmembers()]
  assert len(ns)==len(set(ns)) and all(m.isfile() and Path(m.name).name==m.name and not m.name.startswith('.') for m in t.getmembers())
  got={}
  for line in t.extractfile('SHA256SUMS').read().decode().splitlines():
   sh,n=line.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',sh) and n in ns and n not in got
   b=t.extractfile(n).read();assert H(b)==sh,n;got[n]=b
  assert set(got)==set(ns)-{'SHA256SUMS'}
 return got
def validate_stage_members(f,label,expected,source,script,strict_source_pins):
 # This generic validator is tested on synthetic packaging separately. The
 # real publisher calls it only with hardcoded prior.STAGES[label] and fixed
 # source hashes; no environment flag or input can substitute accepted SHA.
 rec=json.loads(f['receipt.json']);module=expected['module'];raw=expected['raw']
 assert rec['stage']==label and rec['module']==module and rec['raw_sha256']==raw and rec['prior_accepted_raw_sha256']==raw
 assert H(f[module+'.olean'])==raw and len(f[module+'.olean'])==rec['raw_bytes']
 assert rec['prior_actual_run']==prior.PRIOR_RUN and rec['prior_actual_job']==prior.PRIOR_JOB
 assert rec['prior_actual_log_sha256']==prior.PRIOR_LOG_SHA and H(f[LOG])==prior.PRIOR_LOG_SHA
 axes=prior.verify_prior_log(f[LOG])
 assert rec['prior_actual_standard3']==axes[label] and rec['prior_actual_exact_type_count']==expected['count'] and rec['prior_actual_subset_constant_count']==expected['subset']
 assert rec['prior_actual_source_commit']==prior.PRIOR_SOURCE and rec['prior_actual_script_sha256']==prior.PRIOR_SCRIPT
 assert rec['prior_accepted_archive_sha256']==expected['old_archive_sha'] and rec['prior_accepted_archive_bytes']==expected['old_archive_bytes']
 assert rec['prior_actual_independent_K_cumulative_module']==prior.STAGES['Broad']['module'] and rec['prior_actual_independent_K_cumulative_raw_sha256']==prior.STAGES['Broad']['raw']
 assert rec['restored_raw_byte_identical'] and rec['prior_independent_K_transferred_by_exact_raw_sha_identity']
 assert not rec['independent_K_recomputed'] and not rec['prior_exact_type_recomputed'] and rec['old_source_recompiled']==0
 assert rec['reconstructed_stock_kernel_doCheck_true'] and rec['native_parent_sha256']==prior.ROOTS
 assert rec['native_parent_count']==6153 and rec['standard_fixed_count']==4873 and rec['standard_fixed_facets']==29238
 assert rec['new_outer_archive_is_recovery_receipt_not_old_archive'] and not rec['official_root_changed'] and not rec['cut_count_changed'] and not rec['nine_input_count_changed']
 assert rec['reconstruction_source_commit']==source and rec['reconstruction_script_sha256']==script
 for name,sha in strict_source_pins.items():assert H(f[name])==sha,name
 pinrows=json.loads(f['exact-prior-accepted-grid-donor-pins.json'])
 donor=json.loads(f['actual-donor-readback.json'])
 assert donor=={n:sha for v in pinrows for n,sha in v['raw'].items()} and len(donor)==19
 assert 'ACTUAL_NATIVE_ALL_SELECTED 6153 2846429176' in f['actual-native-restore.log'].decode()
 assert 'ACTUAL_STANDARD_ALL_SIX_FACETS 29238 4873' in f['actual-standard-facet-restore.log'].decode()
 assert f['actual-original-four-native-facets.log'].decode().count('ACTUAL_NATIVE_ORIGINAL_FACET_EXACT ')==4
 rt=f['fixed-runtime-mathlib-pins.log'].decode()
 assert 'actual_runtime_sha256=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in rt
 assert '0df444a360eaa60ab8c11dca51a86af692955474' in rt
 assert re.fullmatch('[0-9a-f]{64}  logs/mathlib-cache.log\n',f['actual-mathlib-cache.sha256'].decode())
 g=json.loads(f[TAG+'.json']);gl=f[TAG+'.log'].decode(errors='strict')
 assert g['log_sha256']==H(f[TAG+'.log']) and g['actual_peakKiB']<=CAP and g['capKiB']==CAP
 assert gl.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_START')==1 and gl.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_DONE')==1
 assert f'ACTUAL_CUMULATIVE_STAGE_RAW_WRITTEN {module} ' in gl and f'ACTUAL_STAGE_ROOTS_STANDARD3 {module} ' in gl
 assert module in f['successful-doCheck-stages.txt'].decode().splitlines()
 return rec
def main():
 assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REPOSITORY')==REPO and os.environ.get('GITHUB_REF_NAME')==BRANCH
 source=os.environ['H3_EXPECTED_COMMON_GRID_RECOVERY_SOURCE_COMMIT'];script=os.environ['H3_EXPECTED_COMMON_GRID_RECOVERY_SCRIPT_SHA'];assert re.fullmatch('[0-9a-f]{40}',source) and script==SCRIPT
 stage=Path(os.environ['RUNNER_TEMP'])/'h3-fbfc-common-latest267-recovered-grid-stage-dec28'
 token=os.environ.pop('H3_RESULT_TOKEN','');assert token and len(token)>12
 candidate=Path(os.environ['RUNNER_TEMP'])/'h3-fbfc-common-latest267-unaccepted-recovery-candidates-dec28'/'candidate-index.json'
 if candidate.is_file():
  print('H3_RECOVERY_PUBLISHER_STOPPED_UNACCEPTED_RAW_SHA_MISMATCH_CANDIDATE_ARTIFACT_ONLY_NO_WRITE',flush=True);return
 if not (stage/'actual-proof-ready.tsv').is_file():
  print('H3_RECOVERY_PUBLISHER_NO_PREVIOUSLY_ACCEPTED_RAW_RECONSTRUCTED_NO_WRITE',flush=True);return
 ready=[]
 for line in (stage/'actual-proof-ready.tsv').read_text().splitlines():
  name,size,sha,mod,raw=line.split('\t')
  label,=[k for k,v in prior.STAGES.items() if v['module']==mod]
  assert name==f'H3-FBFC-Recovered-Previously-K-Accepted-Native-{label}-Exact-Raw-Run52302167375-Dec28.tar.xz' and raw==prior.STAGES[label]['raw']
  b=(stage/name).read_bytes();assert len(b)==int(size) and H(b)==sha
  ready.append((label,name,b,mod,raw))
 assert 0<len(ready)<=3 and len(set(x[0] for x in ready))==len(ready) and sum(len(x[2]) for x in ready)<=MAX_TOTAL
 idx=[{'label':x[0],'archive':x[1],'bytes':len(x[2]),'sha256':H(x[2]),'module':x[3],'raw_sha256':x[4]} for x in ready]
 assert json.loads((stage/'actual-grid-stage-index.json').read_text())==idx
 strict_pins={GEN:prior.GEN_SHA,'exact-native-provider-plan.json.gz':PLAN_SHA,'exact-prior-accepted-grid-donor-pins.json':DONOR_SHA,
             'verify-actual-prior-native-grid-acceptance-recovery-dec28.py':'b131d7d33e459ec456ec803998cb410b66134b6a941ed4cea254481a1b11bcda'}
 rows=[]
 for row,(_,_,data,_,_) in zip(idx,ready):
  f=archive_members(data)
  rec=validate_stage_members(f,row['label'],prior.STAGES[row['label']],source,script,strict_pins)
  rows.append({**row,'prior_accepted_archive_sha256':rec['prior_accepted_archive_sha256'],'prior_actual_standard3':rec['prior_actual_standard3']})
 def api(method,endpoint,payload=None,allow404=False):
  data=None if payload is None else json.dumps(payload,separators=(',',':')).encode()
  req=urllib.request.Request('https://api.github.com/repos/'+REPO+endpoint,data=data,method=method,headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','Content-Type':'application/json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'H3-explicit-recovered-prior-proof-custody'})
  try:
   with urllib.request.urlopen(req,timeout=120) as f:return json.loads(f.read())
  except urllib.error.HTTPError as e:
   if e.code==404 and allow404:return None
   raise SystemExit('authorized GitHub API failed closed: '+method+' '+endpoint.split('?')[0]+' status='+str(e.code))
 def public_raw(commit,path):
  u='https://raw.githubusercontent.com/'+REPO+'/'+commit+'/'+urllib.parse.quote(path,safe='/')
  for j in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(u,headers={'Accept-Encoding':'identity','User-Agent':'H3-immutable-recovered-prior-grid-custody'}),timeout=120) as f:return f.read()
   except (urllib.error.HTTPError,urllib.error.URLError):
    if j==3:raise SystemExit('immutable readback failed; do not claim saved')
    time.sleep(2**j)
 files={};archives=[]
 for row,(_,_,data,_,_) in zip(rows,ready):
  parts=[]
  for i,o in enumerate(range(0,len(data),PART)):
   b=data[o:o+PART];n=row['label']+'.tar.xz.part'+f'{i:03d}';files[PREFIX+n]=b
   parts.append({'name':n,'offset':o,'bytes':len(b),'sha256':H(b),'git_blob_sha':gitsha(b)})
  archives.append({**row,'parts':parts})
 manifest={'kind':'recovery only of previously actually K accepted original physical grids, raw byte identity, new recovery archive wrapping old proofs',
 'repo':REPO,'branch':BRANCH,'prior_actual_run':prior.PRIOR_RUN,'prior_actual_job':prior.PRIOR_JOB,'prior_actual_source_commit':prior.PRIOR_SOURCE,
 'prior_actual_log_sha256':prior.PRIOR_LOG_SHA,'prior_independent_K_cumulative_module':prior.STAGES['Broad']['module'],'prior_independent_K_cumulative_raw_sha256':prior.STAGES['Broad']['raw'],
 'reconstruction_source_commit':source,'reconstruction_script_sha256':script,'prior_original_root_raw_sha256':prior.ROOTS,
 'independent_K_recomputed':False,'new_mathematical_acceptance':False,'official_root_changed':False,'cut_count_changed':False,'nine_input_count_changed':False,
 'archive_total_bytes':sum(len(x[2]) for x in ready),'archives':archives}
 files[PREFIX+'manifest.json']=jbytes(manifest)
 ref='/git/ref/heads/'+urllib.parse.quote(BRANCH,safe='/')
 head=api('GET',ref)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head)
 tree=api('GET','/git/commits/'+head)['tree']['sha'];assert re.fullmatch('[0-9a-f]{40}',tree)
 for path in files:
  if api('GET','/contents/'+urllib.parse.quote(path,safe='/')+'?ref='+head,allow404=True) is not None:raise SystemExit('exact recovery one-time destination already exists; no overwrite')
 print('H3_RECOVERY_APPEND_ALL_DESTINATIONS_ABSENT',head,len(files),manifest['archive_total_bytes'],flush=True)
 entries=[]
 for path,b in files.items():
  z=api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'});assert z['sha']==gitsha(b)
  entries.append({'path':path,'mode':'100644','type':'blob','sha':z['sha']})
 tr=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
 commit=api('POST','/git/commits',{'tree':tr,'parents':[head],'message':'H3 recover exact prior K accepted physical Grid raw after lost publisher custody'})['sha']
 assert re.fullmatch('[0-9a-f]{40}',commit)
 print('H3_RECOVERY_NONFORCE_APPEND_COMMIT_PREPARED',commit,flush=True)
 assert api('PATCH','/git/refs/heads/'+urllib.parse.quote(BRANCH,safe='/'),{'sha':commit,'force':False})['object']['sha']==commit
 assert public_raw(commit,PREFIX+'manifest.json')==files[PREFIX+'manifest.json']
 for row in archives:
  ret=[]
  for p in row['parts']:
   b=public_raw(commit,PREFIX+p['name']);assert len(b)==p['bytes'] and H(b)==p['sha256'] and gitsha(b)==p['git_blob_sha'];ret.append(b)
  data=b''.join(ret);assert len(data)==row['bytes'] and H(data)==row['sha256']
  f=archive_members(data);assert H(f[row['module']+'.olean'])==row['raw_sha256']
  print('H3_RECOVERY_ACTUAL_IMMUTABLE_ARCHIVE_READBACK',row['label'],row['raw_sha256'],row['sha256'],row['bytes'],len(row['parts']),flush=True)
 print('H3_RECOVERY_ACTUAL_PUBLISHED_IMMUTABLE_READBACK',commit,'manifest',PREFIX+'manifest.json','stages',len(archives),'no new acceptance',flush=True)
if __name__=='__main__':main()
