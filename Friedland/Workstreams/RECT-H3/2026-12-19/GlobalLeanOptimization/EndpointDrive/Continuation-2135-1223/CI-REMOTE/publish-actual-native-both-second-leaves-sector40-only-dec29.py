#!/usr/bin/env python3
"""Only a complete actually independently K checked two-native-second-leaf
transaction above the exact current FA931 root. No previous proof replay,
credential access before actual proof validation or full-closure claim."""
import base64,hashlib,json,os,re,struct,sys,tarfile,time,urllib.request,urllib.error
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
OLD='NativeFiveAfterActualOriginalFA931IntersectionOnTheLatestVerifiedNativeDec29';OLD_SHA='aa2faa2b509c4897a34baee039a3db19ebedb1cf4fd7c8b9a58e78f92ec23f4b'
MOD='NativeFiveAfterBothSecondLeavesIntegralWide29Sector40OnExactCurrentDec29'
ARCHIVE='H3-Actual-Native-Both-Second-Leaves-Original-IW29-Sector40-On-Latest-FA931-Dec29.tar.xz';CAP=128*1024*1024
SRC='GuardedBothActualNativeSecondLeavesExactOriginalPhysicalProviderCallerDec29R2.lean';SRCSHA='4b9f79fbd41146dc2426cb18f8313acd75c0ccf7e6f46e8c17aab145fca417d9'
AUDIT='AuditSavedRawBothActualNativeSecondLeavesIntegralWide29Sector40Dec29.lean';AUDITSHA='a221487b07ef8be1f4d568b22f66299186a3db0f26d9c8528bac3ef8486760dd'
PINS={'actual_current_FA931_raw':(OLD_SHA,149800),'prior_actual_IW29_raw':('ce145e97a3a4c69f6cab9bcc5913041ca11eeffdbb934516610b7b8dd853e66d',33728),'original_left199_provider_raw':('86b8e39086bd8044d48d3404e9b05f47b6ef378a439bca2b391ddab7f36fc0fa',27952),'original_Sector40_provider_raw':('1a5582c02629486ae62116f1af318c2631e102ea6b1c54524f3ada4c9002d881',101960)}
def hb(b):return hashlib.sha256(b).hexdigest()
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def imports(x):
 assert x[:13]==b'olean\x02\x014.33.1';q=lambda i:struct.unpack_from('<Q',x,i)[0]
 b=q(80);off=lambda i:q(i)-b;r=off(88);assert x[r+6]==5
 a=off(r+8);assert x[a+7]==246;n=q(a+8);assert n==q(a+16) and n<10000
 def name(p):
  if p==1:return ''
  po=p-b;assert x[po+7]==1;pa=name(q(po+8));s=off(po+16);k=q(s+8)-1;assert x[s+7]==249 and k<10000
  return (pa+'.'if pa else '')+x[s+32:s+32+k].decode()
 return[name(q(off(a+24+8*i)+8))for i in range(n)]
def schema(r):
 assert r['stage']=='BOTH_SECOND40' and r['actual_accepted'] is True and r['actual_module']==MOD and r['actual_parent_module']==OLD and r['actual_parent_sha256']==OLD_SHA
 assert r['actual_changed_two_literal_paths']==['LLL','LLR'] and r['unchanged_other_four'] is True
 assert r['actual_full_original_provider_constantinfo_comparisons']==40 and r['actual_new_stock_checked_declarations']==7
 assert r['whole_U2_closed'] is False and r['whole_inputs_closed']==4 and r['actual_raw_bytes']>0 and re.fullmatch('[0-9a-f]{64}',r['actual_raw_sha256'])
 assert r['exact_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{MOD}.after'
 assert all(r[k] is True for k in ('stock_doCheck_true','std3_only','actual_saved_raw_original_type_body_and_other_four_audit','fresh_prior_and_final_independent_K_exit0','no_original_pzero_IW_FA_geometry_replay'))
def validate():
 D=P(os.environ['RUNNER_TEMP'])/'h3-native-both-second-sector40-accepted'
 idx=D/'RETURN-READY.json'
 if not idx.is_file():return None
 q=json.loads(idx.read_text());r=q['actual_receipt'];schema(r)
 assert q['stage']=='BOTH_SECOND40' and q['actual_accepted'] is True and q['archive']==ARCHIVE
 a=D/ARCHIVE;assert a.is_file() and not a.is_symlink() and 0<a.stat().st_size==q['bytes']<=CAP and hf(a)==q['sha256']
 assert {f.name for f in D.iterdir()}=={'RETURN-READY.json',ARCHIVE}
 data={}
 with tarfile.open(a,'r:xz')as t:
  for e in t:
   assert e.isfile() and P(e.name).name==e.name and e.name not in data and e.size<CAP
   data[e.name]=t.extractfile(e).read()
 ledger={}
 for l in data['SHA256SUMS'].decode().splitlines():
  v,k=l.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',v) and k not in ledger;ledger[k]=v
 assert len(data)==q['all_members_count'] and set(data)==set(ledger)|{'SHA256SUMS'} and all(hb(data[k])==v for k,v in ledger.items())
 assert json.loads(data['ACTUAL-BOTH-SECOND40-ACCEPTED-RECEIPT.json'])==r
 raw=data[MOD+'.olean'];assert len(raw)==r['actual_raw_bytes'] and hb(raw)==r['actual_raw_sha256'] and imports(raw)==[OLD]
 assert hb(data[SRC])==SRCSHA and hb(data[AUDIT])==AUDITSHA
 providers=json.loads(data['ACTUAL-NATIVE-BOTH-SECOND-PROVIDER-PINS.json']);assert all(providers[k]['sha256']==v and providers[k]['bytes']==n for k,(v,n)in PINS.items())
 assert 'ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in data['actual-runtime-sha.log'].decode()
 def checked(n):
  m=json.loads(data[n+'.metrics.json']);assert m['actual_exit']==0 and m['reason'] is None
  return data[n].decode()
 stock=checked('actual-both-second-stock-kernel.log')
 for l,c in [('CURRENT_FA_ROOT',30),('ACTUAL_IW29',7),('ORIGINAL_LEFT199',1),('ORIGINAL_SECTOR40',2)]:assert f'ACTUAL_NATIVE_BOTH_SECOND_COMPLETE_PROVIDER_COMPARISON {l} {c}' in stock
 assert len(re.findall(r'^EXACT_NATIVE_BOTH_SECOND_ORIGINAL_PROVIDER_FULL_CONSTANTINFO ',stock,re.M))==40 and len(re.findall(r'^ACTUAL_STOCK_KERNEL_DOCHECK_TRUE ',stock,re.M))==7
 assert f'ORIGINAL_EXACT_H3_PARENT {OLD} BOTH_REAL_SECOND_CHANGES LLLLLR OTHER_LITERAL_LEAVES_IDENTICAL 4 SEVEN_STOCK_KERNEL_DOCHECK_TRUE' in stock
 ax=re.findall(r'ACTUAL_TRANSITIVE_ORIGINAL_SECTOR40_ROOT_STD3\s+\[([^\]]*)\]; visited=(\d+)',stock)
 assert len(ax)==3 and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<={'Quot.sound','Classical.choice','propext'} and int(v)>0 for s,v in ax)
 assert 'INDEPENDENT_OBJECT_COMPARISON_ACTUAL_NATIVE_BOTH_SECOND_LEAVES_ONLY_IW_AND_ORIGINAL_SECTOR40' in checked('actual-both-second-saved-raw-audit.log')
 for l,target in [('actual-current-FA931-root-independent-K.log',OLD),('actual-both-second-final-independent-K.log',MOD)]:
  x=checked(l);assert 'replaying '+target in x.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',x,re.I)
 print('ACTUAL_BOTH_SECOND40_PREVALIDATED_EXACT_ARCHIVE',r['actual_raw_sha256'],q['bytes'],q['sha256'],flush=True)
 return D,a,idx,q,ledger,hb(data['SHA256SUMS'])
def selftest():
 r={'stage':'BOTH_SECOND40','actual_accepted':True,'actual_module':MOD,'actual_parent_module':OLD,'actual_parent_sha256':OLD_SHA,'actual_changed_two_literal_paths':['LLL','LLR'],'unchanged_other_four':True,'actual_full_original_provider_constantinfo_comparisons':40,'actual_new_stock_checked_declarations':7,'whole_U2_closed':False,'whole_inputs_closed':4,'actual_raw_bytes':1,'actual_raw_sha256':'a'*64,'exact_type':f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{MOD}.after'}
 r.update({k:True for k in ('stock_doCheck_true','std3_only','actual_saved_raw_original_type_body_and_other_four_audit','fresh_prior_and_final_independent_K_exit0','no_original_pzero_IW_FA_geometry_replay')})
 schema(r)
 for k,v in [('actual_changed_two_literal_paths',['LLR']),('actual_parent_sha256','a'*64),('whole_U2_closed',True),('fresh_prior_and_final_independent_K_exit0',False),('actual_full_original_provider_constantinfo_comparisons',39)]:
  try:schema({**r,k:v})
  except AssertionError:pass
  else:raise RuntimeError('invalid synthetic receipt not rejected '+k)
 print('BOTH_SECOND40_PUBLISHER_SCHEMA_SELFTEST_NO_MATH_NO_GIT_PASS')
def main():
 if sys.argv[1:]==['--selftest']:selftest();return
 assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF_NAME']==BRANCH
 actual=validate()
 if sys.argv[1:]==['--collect']:
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if actual is None:f.write('ready=0\n');return
   D,a,idx,q,ledger,ls=actual;f.write(f'ready=1\narchive={a}\nindex={idx}\n')
  return
 if sys.argv[1:]==['--check-only']:assert actual is not None;return
 assert not sys.argv[1:] and actual is not None
 D,a,idx,q,ledger,ls=actual;r=q['actual_receipt'];identity=r['actual_raw_sha256'];unique=PREFIX+'Actual-Native-Both-Second-Leaves-Sector40-Only-'+identity+'/'
 # Exact validation finished. Only now read the runner publisher credential.
 tok=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+tok,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180)as resp:return json.load(resp)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}')from None
 entries=[];parts=[];head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha']
 assert re.fullmatch('[0-9a-f]{40}',head) and api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 def put(n,b):
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs
  assert base64.b64decode(api('GET','/git/blobs/'+gs)['content'])==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs});return gs
 with a.open('rb')as f:
  while b:=f.read(8_000_000):
   n=a.name+f'.part{len(parts):03d}';gs=put(n,b);parts.append({'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs})
   print('ACTUAL_BOTH_SECOND40_IMMUTABLE_BLOB',n,len(b),hb(b),gs,flush=True)
 assert 1<=len(parts)<=17 and sum(p['bytes']for p in parts)==q['bytes']
 manifest={**q,'parts':parts,'member_sha256':ledger,'sha256sums_sha256':ls,'prior_current_FA931_root_sha256':OLD_SHA,'whole_inputs_closed':4,'new_official_adoption_pending_root_dual_remote_readback':True}
 docs={'MANIFEST.json':(json.dumps(manifest,indent=2)+'\n').encode(),'RETURN-READY.json':idx.read_bytes()}
 for n,b in docs.items():put(n,b)
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Save actually independently checked both native U2 original Sector40 and I/W29 leaf grafts','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_BOTH_SECOND40_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,identity,unique,flush=True)
 assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_BOTH_SECOND40_APPEND_COMMIT',rev,head,identity,flush=True)
 whole=hashlib.sha256();size=0
 for x in parts:
  for i in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+x['path'],headers={'Accept-Encoding':'identity'}),timeout=180)as f:b=f.read(x['bytes']+1)
    assert len(b)==x['bytes'] and hb(b)==x['sha256'] and blob(b)==x['git_blob'];break
   except (OSError,AssertionError):
    if i==3:raise
    time.sleep(i+1)
  whole.update(b);size+=len(b)
 assert size==q['bytes'] and whole.hexdigest()==q['sha256']
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as f:assert f.read(len(b)+1)==b
 print('ACTUAL_BOTH_SECOND40_PUBLIC_WHOLE_ALL_MEMBERS_READBACK',rev,unique,size,q['sha256'],identity,flush=True)
if __name__=='__main__':main()
