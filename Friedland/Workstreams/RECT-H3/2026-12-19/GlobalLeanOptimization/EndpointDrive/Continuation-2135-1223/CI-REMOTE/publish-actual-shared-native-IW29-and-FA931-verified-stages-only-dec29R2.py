#!/usr/bin/env python3
"""Only exact independently accepted I/W29 and/or FA931 native roots.
Each stage retains actual raw, logs, original type/body audit and exact
independent K. Do not publish an incomplete candidate or increment whole
input count. No credential access until stage-by-stage actual validation.
"""
import base64,hashlib,json,os,pathlib,re,struct,sys,tarfile,time,urllib.request,urllib.error,shutil
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
P0='NativeFiveAfterBothTrueZeroPrivateHighOnExactCurrentNativeR6Dec29';P0SHA='2867482eecbff288808a1368b71a7f5ebff79b510030de1e1ce70cb9e6ca6dd0'
IW='NativeFiveAfterOriginalIntegralAndWide29OnActualPzeroHigh4OnlyDec29'
FA='NativeFiveAfterActualOriginalFA931IntersectionOnTheLatestVerifiedNativeDec29'
CAP=128*1024*1024
ALLOWED={'Quot.sound','Classical.choice','propext'}
STAGES={'IW29':(IW,'LLR','H3-Actual-Native-Current-IW29-Only-Verified-Original-Leaf-Dec29.tar.xz','GuardedOriginalIntegralWide29ExactPriorRawProviderCheckedCallerDec29R3.lean','c20ea05768056bee14ba7d05dcaefcee73eb3cfd37b4a460b2f8c862d25b76b3','AuditSavedRawIntegralWide29AfterNativePzeroDec29.lean','2831a478775eec77bb9475835b6be32e3ac3ccd23f985105545da668d54073d3'),
 'FA931':(FA,'RL','H3-Actual-Native-Current-FA931-Only-Verified-Original-Intersection-Dec29.tar.xz','InstallActualFA931OnlyOnDynamicVerifiedPriorNativeDec29R2.lean','b495f1a6d80b2d8f2c85ba3de5c32dad34dd3a875c1ddad0f1ae7b5c3190ff8b','AuditSavedRawActualFA931OnlyDynamicDec29.lean','9defe7723745f9d8a02057ae20bf0686e042c46c2ee6273855957358df03c0cb')}
# All source pins must be literal exact 64-hex.
assert all(re.fullmatch('[0-9a-f]{64}',x) for v in STAGES.values() for x in (v[4],v[6]))
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def hb(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def imports(x):
 assert x[:13]==b'olean\x02\x014.33.1'
 q=lambda i:struct.unpack_from('<Q',x,i)[0]
 b=q(80);off=lambda i:q(i)-b;r=off(88);assert x[r+6]==5
 a=off(r+8);assert x[a+7]==246;n=q(a+8);assert n==q(a+16) and n<10000
 def nm(p):
  if p==1:return ''
  po=p-b;assert x[po+7]==1;parent=nm(q(po+8));s=off(po+16);k=q(s+8)-1;assert x[s+7]==249 and k<10000
  return (parent+'.' if parent else '')+x[s+32:s+32+k].decode()
 return [nm(q(off(a+24+8*i)+8)) for i in range(n)]
def schema(stage,r,iw=None):
 n,path,*_=STAGES[stage]
 assert r['actual_accepted'] is True and r['stage']==stage and r['actual_module']==n and r['only_literal_path']==path and r['whole_inputs_closed']==4
 assert r['actual_raw_bytes']>0 and re.fullmatch('[0-9a-f]{64}',r['actual_raw_sha256'])
 assert r['exact_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{n}.after'
 assert all(r[k] is True for k in ['unchanged_other_five','stock_doCheck_true','std3_only','actual_saved_raw_original_type_body_and_other_five_audit','fresh_prior_and_final_independent_K_exit0'])
 if stage=='IW29':
  assert r['actual_parent_module']==P0 and r['actual_parent_sha256']==P0SHA and r['whole_U2_closed'] is False
  assert r['actual_full_four_old_original_provider_constantinfo'] is True and r['no_original_p0_IW_geometry_replay'] is True
 else:
  assert r['whole_FA_closed'] is False and r['actual_original_external_scope_chain_and_five_paid_points_used'] is True and r['no_original_p0_FA_geometry_replay'] is True and r['actual_stock_new_raw_declarations']>=17
  if iw is not None: assert r['actual_parent_module']==IW and r['actual_parent_sha256']==iw['actual_raw_sha256'] and r['actual_full_prior_constantinfo_count']==7
  else: assert r['actual_parent_module']==P0 and r['actual_parent_sha256']==P0SHA and r['actual_full_prior_constantinfo_count']==3
def validate_stage(D,stage,iw=None):
 n,path,name,source,source_sha,audit,audit_sha=STAGES[stage]
 f=D/(stage+'-RETURN-READY.json');assert f.is_file() and not f.is_symlink()
 q=json.loads(f.read_text());r=q['actual_receipt'];schema(stage,r,iw)
 assert q['stage']==stage and q['archive']==name and q['actual_accepted'] is True
 a=D/name;assert a.is_file() and not a.is_symlink() and 0<a.stat().st_size==q['bytes']<=CAP and hf(a)==q['sha256']
 data={}
 with tarfile.open(a,'r:xz')as t:
  for e in t:
   assert e.isfile() and e.size<=CAP and P(e.name).name==e.name and e.name not in data
   data[e.name]=t.extractfile(e).read()
 ledger={}
 for l in data['SHA256SUMS'].decode().splitlines():
  s,k=l.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',s) and k not in ledger;ledger[k]=s
 assert len(data)==q['all_members_count'] and set(data)==set(ledger)|{'SHA256SUMS'} and all(hb(data[k])==v for k,v in ledger.items())
 assert json.loads(data[f'ACTUAL-{stage}-ACCEPTED-RECEIPT.json'])==r
 raw=data[n+'.olean'];assert len(raw)==r['actual_raw_bytes'] and hb(raw)==r['actual_raw_sha256'] and imports(raw)==[r['actual_parent_module']]
 assert hb(data[source])==source_sha and hb(data[audit])==audit_sha
 assert 'ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in data['actual-runtime-sha.log'].decode()
 def checked(k):
  m=json.loads(data[k+'.metrics.json']);assert m['actual_exit']==0 and m['reason'] is None
  return data[k].decode()
 stock=checked(f'actual-{stage}-stock-kernel.log');au=checked(f'actual-{stage}-saved-original-raw-audit.log')
 assert len(re.findall(r'^ACTUAL',stock,re.M))>3
 if stage=='IW29':
  assert 'ONE_REAL_HIGH_CHANGE LLR OTHER_LITERAL_LEAVES_IDENTICAL 5 SEVEN_STOCK_KERNEL_DOCHECK_TRUE' in stock
  assert len(re.findall(r'^EXACT_ALREADY_VERIFIED_ORIGINAL_IW29_PROVIDER_FULL_CONSTANTINFO ',stock,re.M))==4 and len(re.findall(r'^ACTUAL_STOCK_KERNEL_DOCHECK_TRUE ',stock,re.M))==7
  assert 'INDEPENDENT_OBJECT_COMPARISON_ACTUAL_NATIVE_PZERO_PARENT_AND_ORIGINAL_INTEGRAL_WIDE29_ONLY' in au
  ax=re.findall(r'ACTUAL_TRANSITIVE_INTEGRAL_WIDE29_ROOT_STD3\s+\[([^\]]*)\]; visited=(\d+)',stock);assert len(ax)==2
  priorlog='actual-current-pzero-root-independent-K.log'
 else:
  assert len(re.findall(r'^EXACT_PRIOR_ACTUAL_FULL_CONSTANTINFO ',stock,re.M))==r['actual_full_prior_constantinfo_count']
  assert 'FA931_EXACT_ACCEPTED_PURE_REPLAY ' in stock and 'ACTUAL_FA931_EXACT_INTERSECTION_ONLY_RL_ALL_OTHER_FIVE_LITERAL_LEAVES_UNCHANGED_NO_NEW_INPUT_CLOSED' in stock
  assert 'INDEPENDENT_RAW_ACTUAL_FA931_ROOT_TARGET_EXACT ONE_REAL_CHANGE RL OTHER_LITERAL_LEAVES_IDENTICAL 5 ORIGINAL_EXTERNAL_CHAIN_AND_FIVE_PAID_POINTS_USED' in au
  ax=re.findall(r'EXACT_ACTUAL_TRANSITIVE_KERNEL_AXIOMS\s+\[([^\]]*)\]; visited=(\d+)',stock);assert ax
  priorlog='actual-FA931-prior-accepted-independent-K.log'
 assert all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<=ALLOWED and int(v)>0 for s,v in ax)
 for l,target in [(priorlog,r['actual_parent_module']),(f'actual-{stage}-final-independent-K.log',n)]:
  x=checked(l);assert 'replaying '+target in x.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',x,re.I)
 return (a,f,q,ledger,hb(data['SHA256SUMS']))
def collect(D,allow_invalid=False):
 if not D.is_dir():return []
 out=[];iw=None
 for stage in ['IW29','FA931']:
  if (D/(stage+'-RETURN-READY.json')).is_file():
   try:y=validate_stage(D,stage,iw)
   except (AssertionError,KeyError,ValueError,OSError,tarfile.TarError):
    if not allow_invalid:raise
    print('REJECTED_INCOMPLETE_OR_INVALID_STAGE_KEEP_EARLIER_ACCEPTANCE',stage,flush=True);continue
   out.append(y)
   if stage=='IW29':iw=y[2]['actual_receipt']
 assert sum(q['bytes']for _,_,q,_,_ in out)<=CAP
 for a,f,q,_,_ in out:print('ACTUAL_SHARED_NATIVE_STAGE_PREVALIDATED',q['stage'],q['actual_receipt']['actual_raw_sha256'],q['bytes'],q['sha256'],flush=True)
 return out
def selftest():
 r={'actual_accepted':True,'stage':'IW29','actual_module':IW,'only_literal_path':'LLR','whole_inputs_closed':4,'actual_raw_bytes':1,'actual_raw_sha256':'a'*64,'exact_type':f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{IW}.after','actual_parent_module':P0,'actual_parent_sha256':P0SHA,'whole_U2_closed':False}
 r.update({k:True for k in ['unchanged_other_five','stock_doCheck_true','std3_only','actual_saved_raw_original_type_body_and_other_five_audit','fresh_prior_and_final_independent_K_exit0','actual_full_four_old_original_provider_constantinfo','no_original_p0_IW_geometry_replay']})
 schema('IW29',r)
 for k,v in [('only_literal_path','RL'),('whole_U2_closed',True),('fresh_prior_and_final_independent_K_exit0',False),('actual_parent_sha256','a'*64)]:
  try:schema('IW29',{**r,k:v})
  except AssertionError:pass
  else:raise RuntimeError('synthetic corrupted schema accepted '+k)
 print('SHARED_TWO_LEAF_PUBLISHER_SCHEMA_SELFTEST_ONLY_NO_MATH_NO_GIT_PASS')
def main():
 if sys.argv[1:]==['--selftest']:selftest();return
 assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF_NAME']==BRANCH
 source=P(os.environ['RUNNER_TEMP'])/'h3-shared-IW29-FA931-accepted'
 verified=P(os.environ['RUNNER_TEMP'])/'h3-shared-IW29-FA931-validated'
 if sys.argv[1:]==['--collect']:
  accepted=collect(source,allow_invalid=True)
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if not accepted:f.write('ready=0\n');return
   assert not verified.exists();verified.mkdir()
   for a,i,q,_,_ in accepted:
    for x in [a,i]:shutil.copyfile(x,verified/x.name);assert hf(x)==hf(verified/x.name)
   repeated=collect(verified);assert [x[2] for x in accepted]==[x[2] for x in repeated]
   f.write(f'ready=1\nartifact_dir={verified}\n')
  return
 accepted=collect(verified)
 if sys.argv[1:]==['--check-only']:assert accepted;return
 assert not sys.argv[1:] and accepted
 # Read token only after actual per-stage source/raw/receipt/log/ledger validation.
 tok=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+tok,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180)as r:return json.load(r)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}')from None
 final=accepted[-1][2]['actual_receipt'];identity=final['actual_raw_sha256'];unique=PREFIX+'Actual-Native-IW29-FA931-Shared-Staged-Only-'+identity+'/'
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head) and api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 entries=[];docs={};stages=[];allparts=[]
 def put(n,b):
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs
  back=base64.b64decode(api('GET','/git/blobs/'+gs)['content']);assert back==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs});return gs
 for archive,index,q,ledger,lsha in accepted:
  parts=[]
  with archive.open('rb')as f:
   while b:=f.read(8_000_000):
    n=archive.name+f'.part{len(parts):03d}';gs=put(n,b);x={'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs}
    parts.append(x);allparts.append(x);print('ACTUAL_SHARED_NATIVE_LEAF_BLOB',q['stage'],n,len(b),hb(b),gs,flush=True)
  assert sum(x['bytes']for x in parts)==q['bytes'] and 1<=len(parts)<=17
  stages.append({**q,'parts':parts,'member_sha256':ledger,'sha256sums_sha256':lsha})
  docs[index.name]=index.read_bytes()
 manifest={'actual_verified_stages':stages,'selected_latest_actual_receipt':final,'no_whole_input_increment':True,'whole_inputs_closed':4,'prior_exact_pzero_raw':P0SHA,'new_official_adoption_requires_remote_library_byte_readback_by_root':True}
 docs['MANIFEST.json']=(json.dumps(manifest,indent=2)+'\n').encode()
 for n,b in docs.items():put(n,b)
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
 rev=api('POST','/git/commits',{'message':'Save exact independently checked native I/W29 and/or FA931 staged original-scope grafts','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_SHARED_NATIVE_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,identity,unique,flush=True)
 assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_SHARED_NATIVE_APPEND_COMMIT',rev,head,identity,flush=True)
 for stage in stages:
  whole=hashlib.sha256();size=0
  for x in stage['parts']:
   for i in range(4):
    try:
     with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+x['path'],headers={'Accept-Encoding':'identity'}),timeout=180)as r:b=r.read(x['bytes']+1)
     assert len(b)==x['bytes'] and hb(b)==x['sha256'] and blob(b)==x['git_blob'];break
    except (OSError,AssertionError):
     if i==3:raise
     time.sleep(i+1)
   whole.update(b);size+=len(b)
  assert size==stage['bytes'] and whole.hexdigest()==stage['sha256']
  print('ACTUAL_SHARED_NATIVE_LEAF_PUBLIC_IMMUTABLE_WHOLE',stage['stage'],size,stage['sha256'],flush=True)
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as r:assert r.read(len(b)+1)==b
 print('ACTUAL_SHARED_NATIVE_ALL_ACCEPTED_STAGES_PUBLIC_READBACK',rev,unique,len(stages),identity,flush=True)
if __name__=='__main__':main()
