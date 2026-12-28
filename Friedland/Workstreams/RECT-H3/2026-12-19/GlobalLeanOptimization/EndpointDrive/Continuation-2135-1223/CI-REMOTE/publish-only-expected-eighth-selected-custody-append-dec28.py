#!/usr/bin/env python3
"""One narrowly scoped authorized append-only publisher. No math here.
GITHUB_TOKEN is present ONLY in this final workflow step, never printed/saved.
All bytes verified before writing, unique hardcoded prefix, nonforce branch
append, exact immutable Git readback. No artifact/cache storage, PR, or secrets."""
import base64,hashlib,io,json,os,pathlib,re,sys,tarfile,time,urllib.error,urllib.parse,urllib.request
from pathlib import Path
REPO='miracleyacchi-lab/open-math-research'
BRANCH='research/rect-h3-global-lean-plan-20261219'
EXPECTED='abdbf4fea326ac1fdda2254c19b00ede7f474cabf801435a1b512197871c8cfb'
RAW_BYTES=28585344
LITERAL='0e2a68769c7744df390e15970f4f05ba910a6f19aa85b34b186a2ac7443a9e2d'
MOD='NativeSelectedExactEighthScopeOnOriginalNativeSixRecoveryDec28'
PREFIX=('Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/'
        'Continuation-2135-1223/CI-REMOTE/Returns/R6-Eighth-Selected-Custody-'+EXPECTED+'/')
MAX_ARCHIVE=15*1024*1024
PART_BYTES=750000
stage=Path(os.environ['RUNNER_TEMP'])/'h3-eighth-selected-custody-explicit-stage-1228'
assert os.environ.get('GITHUB_ACTIONS')=='true' and os.environ.get('GITHUB_REPOSITORY')==REPO and os.environ.get('GITHUB_REF_NAME')==BRANCH
expected_source=os.environ['H3_EXPECTED_CUSTODY_SOURCE_COMMIT']
assert re.fullmatch('[0-9a-f]{40}',expected_source)
token=os.environ.pop('H3_RESULT_TOKEN', '')
assert token and len(token)>12,'missing authorized ephemeral publisher token'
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
def verify_archive(data,receipt_sha=None):
 assert len(data)<=MAX_ARCHIVE
 with tarfile.open(fileobj=io.BytesIO(data),mode='r:xz') as t:
  ms=t.getmembers();names=[x.name for x in ms]
  assert len(names)==len(set(names)) and all(x.isfile() and Path(x.name).name==x.name and not x.name.startswith('.') for x in ms)
  sums=t.extractfile('SHA256SUMS').read().decode().splitlines()
  expected_names=set(names)-{'SHA256SUMS'}
  got=set()
  for row in sums:
   sha,n=row.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',sha) and n in expected_names and n not in got
   f=t.extractfile(n)
   assert hashlib.file_digest(f,'sha256').hexdigest()==sha,n
   got.add(n)
  assert got==expected_names
  f=t.extractfile(MOD+'.olean')
  assert t.getmember(MOD+'.olean').size==RAW_BYTES and hashlib.file_digest(f,'sha256').hexdigest()==EXPECTED
  rec=t.extractfile('receipt.json').read()
  if receipt_sha is not None:assert h(rec)==receipt_sha
  r=json.loads(rec)
  assert r['module']==MOD and r['raw_sha256']==EXPECTED and r['raw_bytes']==RAW_BYTES
  assert r['literal_root_existing_exact_raw_sha256']==LITERAL and r['literal_root_not_recomputed'] and r['custody_only']
  assert r['selected_declarations']==782 and r['new_cut_count']==0 and r['independent_selected_K']
  assert r['generator_ordinary_strict'] and r['original_selected_stock_doCheck_true'] and r['exact_original_R5_scope_type_body_axiom_audit']
  assert r['original_selected_metadata_exact'] and r['verified_source_commit']==expected_source
 return r
st=json.loads((stage/'stage.json').read_text())
assert Path(st['archive_name']).name==st['archive_name']
archive=stage/st['archive_name'];data=archive.read_bytes()
assert len(data)==st['archive_bytes']<=MAX_ARCHIVE and h(data)==st['archive_sha256']
rec=verify_archive(data,st['receipt_sha256'])
assert rec==st['receipt']
parts=[];files={}
for i,offset in enumerate(range(0,len(data),PART_BYTES)):
 b=data[offset:offset+PART_BYTES];name='selected-exact-custody.tar.xz.part'+f'{i:03d}'
 path=PREFIX+name;files[path]=b
 parts.append({'name':name,'offset':offset,'bytes':len(b),'sha256':h(b),'git_blob_sha':gitsha(b)})
manifest={'kind':'R6 selected-only actual byte-identical custody recovery, no new proof or cut',
          'repo':REPO,'branch':BRANCH,'raw_module':MOD,'raw_bytes':RAW_BYTES,'raw_sha256':EXPECTED,
          'literal_root_existing_raw_sha256':LITERAL,'archive_name':st['archive_name'],
          'archive_bytes':len(data),'archive_sha256':h(data),'parts':parts,'receipt_sha256':st['receipt_sha256'],
          'receipt':rec,'source_commit':expected_source,'restore':'concatenate exact binary part files in listed offset order; verify aggregate SHA, tar member SHA256SUMS and raw .olean SHA; restore with exact already accepted native root and literal8 raw',
          'prior_split_recovery_commit':'bafd0535c182a1e57a16d7b39845aa3b943be286'}
files[PREFIX+'manifest.json']=jsonbytes(manifest)
ref='/git/ref/heads/'+urllib.parse.quote(BRANCH,safe='/')
head=api('GET',ref)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head)
tree=api('GET','/git/commits/'+head)['tree']['sha'];assert re.fullmatch('[0-9a-f]{40}',tree)
for path in files:
 if api('GET','/contents/'+urllib.parse.quote(path,safe='/')+'?ref='+head,allow404=True) is not None:
  raise SystemExit('exact custody destination exists; no overwrite or repeated publish')
print('EXACT_SELECTED_AUTHORIZED_APPEND_CHECKED_ABSENT',head,len(files),len(data),h(data),flush=True)
entries=[]
for path,b in files.items():
 result=api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})
 assert result['sha']==gitsha(b)
 entries.append({'path':path,'mode':'100644','type':'blob','sha':result['sha']})
tr=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
commit=api('POST','/git/commits',{'tree':tr,'parents':[head],
 'message':'H3 R6 exact selected dependency byte-identical custody recovery only; literal root not recomputed'})['sha']
assert re.fullmatch('[0-9a-f]{40}',commit)
print('SELECTED_CUSTODY_APPEND_COMMIT_PREPARED_NONFORCE',commit,flush=True)
# A concurrent writer is not overwritten. No automatic force or second
# ref attempt. Unreferenced object is never reported as saved.
rr=api('PATCH','/git/refs/heads/'+urllib.parse.quote(BRANCH,safe='/'),{'sha':commit,'force':False})
assert rr['object']['sha']==commit
assert public_raw(commit,PREFIX+'manifest.json')==files[PREFIX+'manifest.json']
returned=[]
for part in parts:
 b=public_raw(commit,PREFIX+part['name'])
 assert len(b)==part['bytes'] and h(b)==part['sha256'] and gitsha(b)==part['git_blob_sha']
 returned.append(b)
restored=b''.join(returned)
assert restored==data and h(restored)==manifest['archive_sha256']
verify_archive(restored,manifest['receipt_sha256'])
print('H3_SELECTED_CUSTODY_PUBLISHED_AND_EXACT_IMMUTABLE_GIT_READBACK',commit,EXPECTED,RAW_BYTES,
      'archive',len(data),h(data),'parts',len(parts),'manifest',PREFIX+'manifest.json',flush=True)
