#!/usr/bin/env python3
"""One-time cap custody publisher, separate from token-free mathematics.
Append only fixed two accepted stage archives/cap manifest, independently
validate every raw/member/parent/K/audit marker. No force, no PR or cache,
no artifact storage, no credentials in returned data. Early selection
may be preserved when final cap proof fails; it is not official adoption."""
import base64,hashlib,io,json,os,re,tarfile,time,urllib.error,urllib.parse,urllib.request
from pathlib import Path
REPO="miracleyacchi-lab/open-math-research"
BRANCH="research/rect-h3-global-lean-plan-20261219"
EIGHTH="0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d"
EIGHTH_PARENT="abdbf4fea326ac1fdda2254c19b00ede7f474cabf801435a1b512197871c8cfb"
PURE="69816071364a4e813bdc44d7edccbe2b56c433084246be5a3189ec9a6d2cd243"
EARLY="H3-Actual-Original-External-Quick59-Caps52-Caps-A949-B5618-Selected-Only-Stock-Kernel-Exact-Kernel-Type-Axioms-Independent-K-On-Actual-Eighth-Dec28R6.tar.xz"
FINAL="H3-Actual-Current-Same-Native-Eighth-Six-With-EXACT-Original-FA949-FB5618-Caps-Stock-Kernel-Exact-Independent-Type-And-K-Dec28.tar.xz"
ROOT8="H3-Exact-Git-Restored-Selected-Literal-Eighth-Native-Root8-Remote-Fresh-Type-Axioms-Independent-K-Dec28.tar.xz"
GRID="H3-Actual-Native-Original-TwoLite40-Physical-Grid-With-Canonical-Ready-And-Real-Native-Positive-Core-Without-Width-Strict-Exact-Type-Independent-K-Dec28.tar.xz"
GRIDMOD="ActualCanonicalAndOriginalCoreOnTheExistingNativeTwoLite40PhysicalGridDec28"
GRIDOLD="fbe75881c5aa201048e049db78da1b8a9cf6deb50366098f5ed63e18e5715109"
SELMOD="NativeExactExternalFA949AndFB5618TermsOnActualPriorDec28"
FINALMOD="NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28"
PREFIX=("Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/"
        "Continuation-2135-1223/CI-REMOTE/Returns/NativeCaps949-5618-After-Exact-Eighth-"+EIGHTH+"/")
MAX_ARCHIVE_TOTAL=64*1024*1024
PART_BYTES=750000
stage=Path(os.environ["RUNNER_TEMP"])/"h3-native-fa949-fb5618-actual-publish-stage-1228"
assert os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF_NAME")==BRANCH
expected_hook=os.environ["H3_EXPECTED_VERIFIED_CAP_HOOK_SHA"]
expected_source=os.environ["H3_EXPECTED_VERIFIED_CAP_SOURCE_COMMIT"]
assert re.fullmatch("[0-9a-f]{64}",expected_hook) and re.fullmatch("[0-9a-f]{40}",expected_source)
expected_grid_hook=os.environ["H3_EXPECTED_VERIFIED_GRID_HOOK_SHA"]
expected_grid_source=os.environ["H3_EXPECTED_VERIFIED_GRID_SOURCE_COMMIT"]
assert re.fullmatch("[0-9a-f]{64}",expected_grid_hook) and re.fullmatch("[0-9a-f]{40}",expected_grid_source)
token=os.environ.pop("H3_RESULT_TOKEN","")
assert token and len(token)>12
def h(b):return hashlib.sha256(b).hexdigest()
def gitsha(b):return hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest()
def jsonbytes(x):return (json.dumps(x,ensure_ascii=False,sort_keys=True,indent=2)+'\n').encode()
def api(method,endpoint,payload=None,allow404=False):
 url='https://api.github.com/repos/'+REPO+endpoint
 data=None if payload is None else json.dumps(payload,separators=(',',':')).encode()
 req=urllib.request.Request(url,data=data,method=method,headers={
  'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json',
  'Content-Type':'application/json','X-GitHub-Api-Version':'2022-11-28',
  'User-Agent':'H3-explicit-one-time-selected-custody'})
 try:
  with urllib.request.urlopen(req,timeout=120) as f:return json.loads(f.read())
 except urllib.error.HTTPError as e:
  if e.code==404 and allow404:return None
  # The token and request headers are deliberately never logged.
  raise SystemExit('GitHub authorized API failed closed: '+method+' '+endpoint.split('?')[0]+' status='+str(e.code))
def public_raw(c,path):
 url='https://raw.githubusercontent.com/'+REPO+'/'+c+'/'+urllib.parse.quote(path,safe='/')
 for j in range(4):
  try:
   req=urllib.request.Request(url,headers={'Accept-Encoding':'identity','User-Agent':'H3-custody-immutable-readback'})
   with urllib.request.urlopen(req,timeout=90) as f:return f.read()
  except (urllib.error.HTTPError,urllib.error.URLError):
   if j==3:raise SystemExit('immutable public commit readback failed; do not claim saved custody')
   time.sleep(2**j)

def archive_members(data):
 with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as t:
  names=[x.name for x in t.getmembers()]
  assert len(names)==len(set(names)) and all(x.isfile() and Path(x.name).name==x.name and not x.name.startswith('.') for x in t.getmembers())
  rows=t.extractfile('SHA256SUMS').read().decode().splitlines()
  got={}
  for l in rows:
   sha,n=l.split('  ',1)
   assert re.fullmatch('[0-9a-f]{64}',sha) and n in names and n not in got
   b=t.extractfile(n).read();assert h(b)==sha,n;got[n]=b
  assert set(got)==set(names)-{'SHA256SUMS'}
 return got
def log(f,n,markers):
 s=f[n].decode(errors='strict')
 assert 'sorryAx' not in s
 assert all(k in s for k in markers),(n,markers)
 assert re.search(r'Exit status:\s*0\s*$',s,re.M),(n,'missing successful actual /usr/bin/time receipt')
 return s
def axioms(s,label):
 match=re.search(re.escape(label)+r'\s*#\[(.*?)\]',s)
 assert match,(label,'no actual named kernel axiom list')
 ax={x.strip() for x in match.group(1).split(',') if x.strip()}
 assert ax<={'propext','Classical.choice','Quot.sound'},ax
 return sorted(ax)
def checked_stage(name):
 ready=stage/(name+'.actual-proof-ready.tsv');p=stage/name
 if not ready.is_file():return None
 assert p.is_file()
 n,size,sha=ready.read_text().strip().split('	');assert n==name
 b=p.read_bytes();assert len(b)==int(size) and h(b)==sha and len(b)<=MAX_ARCHIVE_TOTAL
 return b,archive_members(b)
if not stage.is_dir() or not (stage/(EARLY+'.actual-proof-ready.tsv')).is_file():
 assert not (stage/(FINAL+'.actual-proof-ready.tsv')).is_file() and not (stage/(GRID+'.actual-proof-ready.tsv')).is_file()
 # The previously accepted literal root is already fully durable. If fresh
 # restoration was independently verified but no cap stage was obtained,
 # report its exact receipt and archive hash without claiming new cap proof
 # or occupying the one-time immutable cap destination.
 root8=stage/ROOT8
 if root8.is_file():
  b=root8.read_bytes();assert len(b)<=MAX_ARCHIVE_TOTAL
  members=archive_members(b)
  receipt=json.loads(members['receipt.json'])
  assert receipt['raw_sha256']==EIGHTH and receipt['selected_raw_sha256']==EIGHTH_PARENT and receipt['fresh_independent_root8_import_exact_type_axioms'] and receipt['independent_root8_K'] and receipt['no_old_proof_recomputed']
  print('H3_CAP_RESTORE_ONLY_EXISTING_ROOT8_FRESH_RECEIPT',ROOT8,len(b),h(b),json.dumps(receipt,sort_keys=True,separators=(',',':')),flush=True)
 print('H3_CAP_PUBLISHER_NO_VERIFIED_EARLY_OR_FINAL_ARCHIVE_NO_WRITE',flush=True)
 raise SystemExit(0)
cfg=json.loads((stage/'pinned-actual-cap-source-and-parent.json').read_text())
assert cfg['hook_sha256']==expected_hook and cfg['cap_source_commit']==expected_source and cfg['grid_hook_sha256']==expected_grid_hook and cfg['grid_source_commit']==expected_grid_source and cfg['eighth_raw_sha256']==EIGHTH
e=checked_stage(EARLY);assert e is not None
edata,ef=e
assert SELMOD+'.olean' in ef
earlyraw=h(ef[SELMOD+'.olean'])
expected_parent=f"{EIGHTH}  NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28.olean"
assert ef['EXACT-ACTUAL-PARENT-SHA256.txt'].decode().splitlines()==[expected_parent,expected_parent]
sel_log=log(ef,'SELECT-ORIGINAL-EXACT-STOCK-KERNEL.log',['EXACT_NEW_CAP_TERMS_STOCK_KERNEL_REPLAY_DO_CHECK_TRUE ','kernel_exact_type_audits 4','EXACT_TRANSITIVE_CAP_KERNEL_AXIOMS '])
assert len(re.findall(r'^STOCK_KERNEL_EXACT_CAP_TYPE_AUDIT_DOCHECK_TRUE ',sel_log,re.M))==4
axes=axioms(sel_log,'EXACT_TRANSITIVE_CAP_KERNEL_AXIOMS')
log(ef,'SELECT-INDEPENDENT-K.log',['replaying '+SELMOD])
log(ef,'SELECT-GENERATOR-STRICT.log',[])
assert 'no official root yet' in ef['SELECT-KERNEL-ONLY-AUDIT-METHOD.txt'].decode()
f=checked_stage(FINAL)
caps_finalraw=None;finalaxes=None
if f:
 fdata,ff=f
 assert FINALMOD+'.olean' in ff
 caps_finalraw=h(ff[FINALMOD+'.olean'])
 p=ff['EXACT-ALL-PARENT-AND-FINAL-SHAs.txt'].decode().splitlines()
 assert p==['actual Eighth '+EIGHTH,'actual selected original four caps '+earlyraw,'actual prior pure algebra '+PURE,'actual final caps '+caps_finalraw]
 fl=log(ff,'FINAL-ACTUAL-STOCK-KERNEL.log',['ACTUAL_NATIVE_EIGHTH_ROOT_AND_U1_U2_U4_FC_TERMS_UNCHANGED_ONLY_REAL_949_5618_CAPS','EXACT_ACTUAL_TRANSITIVE_KERNEL_AXIOMS','ACTUAL_FINAL_CAP_KERNEL_DIRECT_OBJECT_DECLARATIONS'])
 finalaxes=axioms(fl,'EXACT_ACTUAL_TRANSITIVE_KERNEL_AXIOMS')
 log(ff,'INDEPENDENT-RAW-EXACT-FINAL-TYPES.log',['INDEPENDENT_RAW_EXACT_FINAL_TYPE_AND_OUTSIDE_CAP_VARIABLE_BODY_AUDIT_OK'])
 log(ff,'FINAL-INDEPENDENT-K.log',['replaying '+FINALMOD])
 log(ff,'FINAL-GENERATOR-STRICT.log',[]);log(ff,'FINAL-RAW-AUDIT-GENERATOR-STRICT.log',[])
 assert 'closed_input_count_unchanged' in ff['ACCEPTANCE.txt'].decode()
g=checked_stage(GRID);gridraw=None;gridaxes=None
if g:
 assert f is not None and caps_finalraw
 gdata,gf=g;assert GRIDMOD+'.olean' in gf
 gridraw=h(gf[GRIDMOD+'.olean'])
 expected=['exact original native root '+FINALMOD+' '+caps_finalraw,'exact original native physical old grid raw '+GRIDOLD,'new actual Grid raw '+gridraw]
 assert gf['EXACT_NATIVE_PARENT_AND_ORIGINAL_GRID_AND_NEW_SHA.txt'].decode().splitlines()==expected
 gl=log(gf,'ACTUAL_KERNEL_DIRECT_GRID.log',['EXISTING_ACTUAL_NATIVE_GRID_PRESENT_WITHOUT_REPROOF','ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS'])
 assert len(re.findall(r'^STOCK_KERNEL_DO_CHECK_TRUE_ORIGINAL_GRID_CONSUMER ',gl,re.M))==2
 gridaxes=axioms(gl,'ACTUAL_GRID_TRANSITIVE_KERNEL_AXIOMS')
 log(gf,'INDEPENDENT_EXACT_TWO_GRID_TYPES.log',['INDEPENDENT_ORIGINAL_TWOLITE40_TWO_EXACT_GRID_TYPES_AND_CANONICAL_ORIGINAL_BODIES_MATCH'])
 log(gf,'INDEPENDENT_GRID_K.log',['replaying '+GRIDMOD])
 log(gf,'KernelAttachActualCompleteCanonicalReadyAndOriginalCoreToExistingTwoLite40GridOnActualNativeDec28R3.strict.log',[])
 log(gf,'AuditActualCanonicalAndOriginalCoreToExistingTwoLite40GridRawDec28.strict.log',[])
 assert 'no official finite closure/cut without true residual' in gf['ACCEPTANCE.txt'].decode()
# Root8 fresh physical remote import/audit/K independently performed first.
root8=stage/ROOT8
assert root8.is_file()
root8data=root8.read_bytes();rf=archive_members(root8data)
rr=json.loads(rf['receipt.json'])
assert rr['raw_sha256']==EIGHTH and rr['selected_raw_sha256']==EIGHTH_PARENT and rr['fresh_independent_root8_import_exact_type_axioms'] and rr['independent_root8_K'] and rr['no_old_proof_recomputed']
allowed=[('fresh-eighth-root8-physical-audit',ROOT8,root8data),('accepted-selected-external-caps',EARLY,edata)]
if f:allowed.append(('accepted-final-exact-native-caps',FINAL,fdata))
if g:allowed.append(('accepted-local-original-two-grid-types',GRID,gdata))
assert sum(len(data) for _,_,data in allowed)<=MAX_ARCHIVE_TOTAL
files={};archives=[]
for kind,name,data in allowed:
 parts=[]
 for i,offset in enumerate(range(0,len(data),PART_BYTES)):
  b=data[offset:offset+PART_BYTES];path=kind+'.tar.xz.part'+f'{i:03d}'
  files[PREFIX+path]=b;parts.append({'name':path,'offset':offset,'bytes':len(b),'sha256':h(b),'git_blob_sha':gitsha(b)})
 archives.append({'kind':kind,'archive_name':name,'archive_bytes':len(data),'archive_sha256':h(data),'parts':parts})
manifest={'kind':'actual exact original selected cap terms and only if independently K accepted actual final native cap root',
 'repo':REPO,'branch':BRANCH,'eighth_exact_raw_sha256':EIGHTH,'eighth_selected_parent_raw_sha256':EIGHTH_PARENT,
 'pure_algebra_raw_sha256':PURE,'selected_cap_module':SELMOD,'selected_cap_raw_sha256':earlyraw,'selected_cap_std3':axes,
 'final_cap_module':FINALMOD if f else None,'final_cap_raw_sha256':caps_finalraw,'final_cap_std3':finalaxes,
 'final_exact_native_caps_accepted':f is not None,'early_selected_only_not_official_if_final_absent':f is None,
 'grid_local_module':GRIDMOD if g else None,'grid_local_raw_sha256':gridraw,'grid_local_std3':gridaxes,'grid_local_actual_accepted_not_official_root_change':g is not None,
 'nine_input_closed_count_unchanged':True,'no_new_cut_count':True,'actual_source_commit':expected_source,'actual_cap_hook_sha256':expected_hook,
 'archive_total_bytes':sum(len(x[2]) for x in allowed),'archives':archives,'source_pin':cfg}
files[PREFIX+'manifest.json']=jsonbytes(manifest)
ref='/git/ref/heads/'+urllib.parse.quote(BRANCH,safe='/')
head=api('GET',ref)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head)
tree=api('GET','/git/commits/'+head)['tree']['sha'];assert re.fullmatch('[0-9a-f]{40}',tree)
for path in files:
 if api('GET','/contents/'+urllib.parse.quote(path,safe='/')+'?ref='+head,allow404=True) is not None:
  raise SystemExit('exact cap destination exists; no overwrite or repeated publish')
print('EXACT_CAP_AUTHORIZED_APPEND_CHECKED_ABSENT',head,len(files),manifest['archive_total_bytes'],flush=True)
entries=[]
for path,b in files.items():
 result=api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})
 assert result['sha']==gitsha(b)
 entries.append({'path':path,'mode':'100644','type':'blob','sha':result['sha']})
tr=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
commit=api('POST','/git/commits',{'tree':tr,'parents':[head],
 'message':'H3 actual native finite cap checkpoint, exact verified object archives and fresh Eighth restore only'})['sha']
assert re.fullmatch('[0-9a-f]{40}',commit)
print('CAP_CUSTODY_APPEND_COMMIT_PREPARED_NONFORCE',commit,flush=True)
rr=api('PATCH','/git/refs/heads/'+urllib.parse.quote(BRANCH,safe='/'),{'sha':commit,'force':False})
assert rr['object']['sha']==commit
assert public_raw(commit,PREFIX+'manifest.json')==files[PREFIX+'manifest.json']
for arc in archives:
 returned=[]
 for part in arc['parts']:
  b=public_raw(commit,PREFIX+part['name'])
  assert len(b)==part['bytes'] and h(b)==part['sha256'] and gitsha(b)==part['git_blob_sha']
  returned.append(b)
 data=b''.join(returned);assert len(data)==arc['archive_bytes'] and h(data)==arc['archive_sha256']
 files2=archive_members(data)
 if arc['kind']=='accepted-selected-external-caps':assert h(files2[SELMOD+'.olean'])==earlyraw
 if arc['kind']=='accepted-final-exact-native-caps':assert h(files2[FINALMOD+'.olean'])==caps_finalraw
 if arc['kind']=='accepted-local-original-two-grid-types':assert h(files2[GRIDMOD+'.olean'])==gridraw
 print('H3_CAP_ARCHIVE_EXACT_IMMUTABLE_READBACK',arc['kind'],arc['archive_sha256'],arc['archive_bytes'],len(arc['parts']),flush=True)
print('H3_CAP_CUSTODY_ACTUAL_PUBLISHED_IMMUTABLE_READBACK',commit,'selected',earlyraw,'final',caps_finalraw or 'NOT_ACCEPTED','local_grid',gridraw or 'NOT_ACCEPTED', 'manifest',PREFIX+'manifest.json',flush=True)
