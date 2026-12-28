#!/usr/bin/env python3
"""Explicit one-time, bounded immutable custody of ACTUAL independently K-accepted
physical Grid stages only. No token in the mathematical step and no force/PR."""
import base64,hashlib,io,json,os,re,tarfile,time,urllib.error,urllib.parse,urllib.request
from pathlib import Path
REPO="miracleyacchi-lab/open-math-research"
BRANCH="research/rect-h3-global-lean-plan-20261219"
PREFIX=("Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/"
        "Continuation-2135-1223/CI-REMOTE/Returns/FBFC-Actual-Common-Latest267-Three-Original-Physical-Grids-Dec28R2/")
ROOTS={'Actual267':'59ce17d97e12ce56dff9bf6db1b753893ee76b68db81ce80eb9af91b8e6fb90d',
'Flex40':'c02239b5c17e2212711fc218056039ff592293f481e20d569dec7a23a1a37c62',
'Latest267':'a126045207392f1021370e6cb29cd80fc088daf18c18db7643b335651e0fa76e',
'TwoLite40':'fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109',
'V24Flux':'61a5b6388a0e1bbc6209a90c74c24c828490c03200f34130dd56c4944bae930c'}
STAGES={
'Flex':('ActualCommonAnchorNativeFlexGridDec28','AuditActualFlexIntervalReadyToExistingFlex40GridRawDec28R2.lean','e02cb80c59e1458a17fbdb6e3dcc017b36745d0230b7306f85c2a2613d27c9e1','INDEPENDENT_ORIGINAL_FLEX40_EXACT_GRID_TYPE_AND_INTERVAL_PROOF_BODY_MATCH',1),
'TwoLite':('ActualCommonAnchorNativeTwoLiteGridDec28','AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.lean','fface2927f027ae4cd53eefcb313b106475090f01aa03d20dfd0acbc73a40f94','INDEPENDENT_ORIGINAL_TWOLITE40_TWO_EXACT_GRID_TYPES_AND_CANONICAL_ORIGINAL_BODIES_MATCH',2),
'Broad':('ActualCommonAnchorNativeBroadGridDec28','AuditActualBroadUnconditionalReadyAndGridFromNativeFluxRawDec28.lean','a8b277cf4cf71fb3d6cd526c4d32060aa94f1a82a5123048d788e2f9fd373006','EXACT_RAW_NATIVE_BROAD_READY_AND_GRID_TYPES_AND_REAL_ORIGINAL_FLUX_RULER_CONSUMPTION',2)}
GEN='ActualCommonAnchorGridSingleImportDec28.lean'; GEN_SHA='303ef595fa47cbfb7a0a9887c952fac2f4be72af0da7db18afc1eb9d38434e57'
SUB='AuditCommonAnchorStageExactSubsetDec28.lean'; SUB_SHA='0c8a7cc91cbd4aef12840b90060c52e73b24427db8848e18bf8d9da3d1e859d3'
PLAN_SHA='adfbce40e32be179877d7badcfc45a8aee867956d8535176bcc8823e4c50d36c'
DONOR_SHA='141f7676cc1dab60a2fad63033020d58bb091fecd63dda1b201ea76de8649fac'
CAP=13183593
MAX_ARCHIVE_TOTAL=64*1024*1024
PART_BYTES=750000
ALLOWED={'propext','Classical.choice','Quot.sound'}
stage=Path(os.environ["RUNNER_TEMP"])/"h3-fbfc-common-latest267-actual-grid-publish-stage-dec28"
assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REPOSITORY')==REPO and os.environ.get('GITHUB_REF_NAME')==BRANCH
source=os.environ['H3_EXPECTED_COMMON_GRID_SOURCE_COMMIT'];script=os.environ['H3_EXPECTED_COMMON_GRID_SCRIPT_SHA']
assert re.fullmatch('[0-9a-f]{40}',source) and script=='034543af0b5640bd1707fb8a831208e50a81374e3f1a920db69b67fa25c0a6b2'
token=os.environ.pop('H3_RESULT_TOKEN','');assert token and len(token)>12
def h(b):return hashlib.sha256(b).hexdigest()
def gitsha(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def jbytes(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def api(method,endpoint,payload=None,allow404=False):
 url='https://api.github.com/repos/'+REPO+endpoint
 data=None if payload is None else json.dumps(payload,separators=(',',':')).encode()
 req=urllib.request.Request(url,data=data,method=method,headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','Content-Type':'application/json','X-GitHub-Api-Version':'2022-11-28','User-Agent':'H3-explicit-one-time-common-physical-grid-custody'})
 try:
  with urllib.request.urlopen(req,timeout=120) as f:return json.loads(f.read())
 except urllib.error.HTTPError as ex:
  if ex.code==404 and allow404:return None
  raise SystemExit('GitHub authorized API failed closed: '+method+' '+endpoint.split('?')[0]+' status='+str(ex.code))
def public_raw(c,path):
 u='https://raw.githubusercontent.com/'+REPO+'/'+c+'/'+urllib.parse.quote(path,safe='/')
 for j in range(4):
  try:
   with urllib.request.urlopen(urllib.request.Request(u,headers={'Accept-Encoding':'identity','User-Agent':'H3-immutable-common-grid-custody'}),timeout=120) as f:return f.read()
  except (urllib.error.HTTPError,urllib.error.URLError):
   if j==3:raise SystemExit('immutable readback failed; do not claim saved')
   time.sleep(2**j)
def archive_members(data):
 with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as t:
  ns=[m.name for m in t.getmembers()]
  assert len(ns)==len(set(ns)) and all(m.isfile() and Path(m.name).name==m.name and not m.name.startswith('.') for m in t.getmembers())
  checks={};got={}
  for line in t.extractfile('SHA256SUMS').read().decode().splitlines():
   sh,n=line.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',sh) and n in ns and n not in checks
   b=t.extractfile(n).read();assert h(b)==sh,n;checks[n]=sh;got[n]=b
  assert set(got)==set(ns)-{'SHA256SUMS'}
 return got
def successful_phase(f,tag,markers=()):
 log=f[tag+'.log'].decode(errors='strict');q=json.loads(f[tag+'.json'])
 assert q['phase']==tag and q['status']==0 and q['success'] and q['reason'] is None and q['actual_peakKiB']<=CAP and q['capKiB']==CAP
 assert q['log_sha256']==h(f[tag+'.log'])
 assert re.search(r'Exit status:\s*0\s*$',log,re.M)
 assert all(x in log for x in markers),(tag,markers)
 return log
if not (stage/'.actual-proof-ready.tsv').is_file():
 print('H3_COMMON_GRID_PUBLISHER_NO_ACTUAL_INDEPENDENT_K_ACCEPTED_OUTPUT_NO_WRITE',flush=True);raise SystemExit(0)
ready=[]
for l in (stage/'.actual-proof-ready.tsv').read_text().splitlines():
 n,size,sha,mod,raw=l.split('\t')
 label,=[k for k,v in STAGES.items() if mod==v[0]]
 assert n==f'H3-FBFC-Actual-Common-Latest267-Native-{label}-Physical-Grid-Exact-Type-Standard3-Independent-Cumulative-K-Dec28.tar.xz'
 assert re.fullmatch('[0-9a-f]{64}',sha) and re.fullmatch('[0-9a-f]{64}',raw)
 b=(stage/n).read_bytes();assert len(b)==int(size) and h(b)==sha
 ready.append((label,n,b,mod,raw))
assert 0<len(ready)<=3 and len(set(x[0] for x in ready))==len(ready) and sum(len(x[2]) for x in ready)<=MAX_ARCHIVE_TOTAL
idxfile=stage/'actual-grid-stage-index.json'
expected_index=[{'stage':label,'archive':name,'bytes':len(b),'sha256':h(b),'raw_sha256':raw,'module':mod} for label,name,b,mod,raw in ready]
if idxfile.is_file():
 assert json.loads(idxfile.read_text())==expected_index,'actual stage index and exact ready markers differ'
else:
 print('H3_COMMON_GRID_STAGE_INDEX_ABSENT_AFTER_STAGE_WRITES_REVERIFY_EXACT_TSV_AND_ALL_RECEIPTS_ONLY',flush=True)
verified=[];finals=set()
for label,name,b,mod,raw in ready:
 f=archive_members(b); rec=json.loads(f['receipt.json']);_,aud,audsha,type_marker,count=STAGES[label]
 assert rec['stage']==label and rec['module']==mod and rec['raw_sha256']==raw and h(f[mod+'.olean'])==raw
 assert rec['capsule_commit']==source and rec['capsule_sha256']==script and rec['actual_original_roots']==ROOTS
 assert rec['actual_exact_type_count']==count and rec['std3_only'] and rec['actual_stock_doCheck_true'] and rec['all_stage_raw_declarations_verified_exact_subset_of_cumulative_K']
 assert rec['original_native_module_count']==6153 and rec['standard_fixed_count']==4873 and rec['standard_fixed_facet_count']==29238
 assert rec['old_source_recompiled']==0 and not rec['old_current_official_imported'] and not rec['cut_count_increased'] and not rec['whole_input_closed']
 assert h(f[GEN])==GEN_SHA and h(f[aud])==audsha and h(f[SUB])==SUB_SHA
 assert h(f['exact-native-provider-plan.json.gz'])==PLAN_SHA and h(f['exact-prior-accepted-grid-donor-pins.json'])==DONOR_SHA
 assert 'ACTUAL_NATIVE_ALL_SELECTED 6153 2846429176' in f['actual-native-restore.log'].decode()
 assert 'ACTUAL_STANDARD_ALL_SIX_FACETS 29238 4873' in f['actual-standard-facet-restore.log'].decode()
 assert f['actual-original-four-native-facets.log'].decode().count('ACTUAL_NATIVE_ORIGINAL_FACET_EXACT ')==4
 assert '0df444a360eaa60ab8c11dca51a86af692955474' in f['fixed-runtime-mathlib-pins.log'].decode()
 assert '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in f['fixed-runtime-mathlib-pins.log'].decode()
 donor=json.loads(f['actual-donor-readback.json']);pins=json.loads(f['exact-prior-accepted-grid-donor-pins.json'])
 assert donor=={n:sha for v in pins for n,sha in v['raw'].items()} and len(donor)==19
 for x in [GEN,aud,SUB]:successful_phase(f,'strict-'+Path(x).stem)
 klog=f['stock-kernel-one-native-import-three-physical-consumers.log'].decode(errors='strict')
 g=json.loads(f['stock-kernel-one-native-import-three-physical-consumers.json'])
 assert g['log_sha256']==h(f['stock-kernel-one-native-import-three-physical-consumers.log']) and g['actual_peakKiB']<=CAP and g['capKiB']==CAP
 assert klog.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_START')==1 and klog.count('ACTUAL_COMMON_ANCHOR_LATEST267_STOCK_KERNEL_IMPORT_DONE')==1
 assert f'ACTUAL_CUMULATIVE_STAGE_RAW_WRITTEN {mod} ' in klog and f'ACTUAL_STAGE_ROOTS_STANDARD3 {mod} ' in klog
 assert mod in f['successful-doCheck-stages.txt'].decode().splitlines()
 stage_roots=next(x for x in klog.splitlines() if x.startswith('ACTUAL_STAGE_ROOTS_STANDARD3 '+mod+' '))
 yn='RectangularH3.Backwards107.YearEnd.'
 expected_roots={
   'Flex':['actual_unconditional_Flex40_grid_at_every_original_complete_interval_ready_dec28'],
   'TwoLite':['actual_unconditional_TwoLite40_grid_at_every_original_complete_canonical_ready_dec28','actual_grid_from_original_true_positive_core_and_exact_real_seats_without_any_width_dec28'],
   'Broad':['actual_original_broad_scalar_certificate_implies_canonical_ready_consuming_the_original_V24_fluxBox_no_width_dec28','actual_original_broad_scalar_certificate_grids_using_exact_native_flux_ruler_and_existing_TwoLite40_geometry_dec28']}[label]
 assert len(expected_roots)==count and all(yn+n in stage_roots for n in expected_roots)
 if label=='Broad':
  assert 'ACTUAL_ORIGINAL_V24_FLUX_AND_RULER_SUPPLIES_DISCHARGED' in klog and 'ACTUAL_EXISTING_NATIVE_V24FLUX_RULER_AND_TWOLITE_GRID_FULLY_CONSUMED' in klog
 else:
  assert all('STOCK_KERNEL_DO_CHECK_TRUE_ORIGINAL_GRID_CONSUMER '+yn+n in klog for n in expected_roots)
 # Parse the actual axiom set immediately preceding this stage-root marker.
 prior=klog.split('ACTUAL_STAGE_ROOTS_STANDARD3 '+mod+' ',1)[0]
 axes=re.findall(r'ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS \[([^\]]*)\]',prior)
 assert axes
 ax={x.strip() for x in axes[-1].split(',') if x.strip()};assert ax<=ALLOWED
 successful_phase(f,'exact-raw-type-'+label,[type_marker])
 final=rec['independent_K_cumulative_module'];finalsha=rec['independent_K_cumulative_raw_sha256']
 assert re.fullmatch('[0-9a-f]{64}',finalsha)
 successful_phase(f,'independent-K-latest-cumulative',['replaying '+final])
 successful_phase(f,'exact-cumulative-subset-'+label,['ALL_STAGE_EXACT_TYPES_AND_BODIES_PRESENT_IN_LATEST_CUMULATIVE_INDEPENDENT_K_RAW'])
 finals.add((final,finalsha));verified.append({'label':label,'archive':name,'bytes':len(b),'sha256':h(b),'module':mod,'raw_sha256':raw,'actual_std3':sorted(ax),'exact_type_count':count})
assert len(finals)==1
final,finalsha=next(iter(finals));assert any(mod==final and raw==finalsha for _,_,_,mod,raw in ready),'do not publish accepted earlier stage without actual cumulatively independently K-checked raw'
# One append-only immutable transaction, bounded raw blobs; all bytes independently read back.
files={};archives=[]
for row,(_,name,data,_,_) in zip(verified,ready):
 parts=[]
 for i,o in enumerate(range(0,len(data),PART_BYTES)):
  b=data[o:o+PART_BYTES];path=row['label']+'.tar.xz.part'+f'{i:03d}'
  files[PREFIX+path]=b;parts.append({'name':path,'offset':o,'bytes':len(b),'sha256':h(b),'git_blob_sha':gitsha(b)})
 archives.append({**row,'parts':parts})
manifest={'kind':'actual independently K-verified original physical Grid proofs, smaller common Latest267 anchor',
'repo':REPO,'branch':BRANCH,'source_commit':source,'script_sha256':script,'original_root_raw_sha256':ROOTS,
'independent_K_cumulative_module':final,'independent_K_cumulative_raw_sha256':finalsha,'archive_total_bytes':sum(len(x[2]) for x in ready),
'actual_original_stage_index_present':idxfile.is_file(),'official_root_changed':False,'nine_input_closed_count_changed':False,'cut_count_changed':False,'archives':archives}
files[PREFIX+'manifest.json']=jbytes(manifest)
ref='/git/ref/heads/'+urllib.parse.quote(BRANCH,safe='/')
head=api('GET',ref)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head)
tree=api('GET','/git/commits/'+head)['tree']['sha'];assert re.fullmatch('[0-9a-f]{40}',tree)
for path in files:
 if api('GET','/contents/'+urllib.parse.quote(path,safe='/')+'?ref='+head,allow404=True) is not None:
  raise SystemExit('one-time exact destination already exists; no overwrite or re-publish')
print('H3_COMMON_GRID_APPEND_ALL_DESTINATIONS_ABSENT',head,len(files),manifest['archive_total_bytes'],flush=True)
entries=[]
for path,b in files.items():
 v=api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'});assert v['sha']==gitsha(b)
 entries.append({'path':path,'mode':'100644','type':'blob','sha':v['sha']})
tr=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
commit=api('POST','/git/commits',{'tree':tr,'parents':[head],'message':'H3 exact native original physical Grid stages independently verified on common Latest267 anchor'})['sha']
assert re.fullmatch('[0-9a-f]{40}',commit)
print('H3_COMMON_GRID_NONFORCE_APPEND_COMMIT_PREPARED',commit,flush=True)
assert api('PATCH','/git/refs/heads/'+urllib.parse.quote(BRANCH,safe='/'),{'sha':commit,'force':False})['object']['sha']==commit
assert public_raw(commit,PREFIX+'manifest.json')==files[PREFIX+'manifest.json']
for row in archives:
 ret=[]
 for part in row['parts']:
  b=public_raw(commit,PREFIX+part['name']);assert len(b)==part['bytes'] and h(b)==part['sha256'] and gitsha(b)==part['git_blob_sha'];ret.append(b)
 data=b''.join(ret);assert len(data)==row['bytes'] and h(data)==row['sha256']
 f=archive_members(data);assert h(f[row['module']+'.olean'])==row['raw_sha256']
 print('H3_COMMON_GRID_ACTUAL_IMMUTABLE_ARCHIVE_READBACK',row['label'],row['raw_sha256'],row['sha256'],row['bytes'],len(row['parts']),flush=True)
print('H3_COMMON_GRID_ACTUAL_PUBLISHED_IMMUTABLE_READBACK',commit,'manifest',PREFIX+'manifest.json', 'independent_K',final,finalsha,'stages',len(archives),'cut unchanged',flush=True)
