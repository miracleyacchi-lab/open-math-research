#!/usr/bin/env python3
"""Only actual independently checked U2 high-port transfer or literal LLR
native-root result. No proof compilation. Credential read only after exact
receipt/archive/body/type/K validation. Immutable nonforce append, public readback.
"""
import base64,hashlib,json,os,pathlib,re,sys,tarfile,time,urllib.request,urllib.error
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
OLD='NativeFiveAfterActualExternalWholeFirst133OnExactVerifiedCurrentNativeRootDec28';OLD_SHA='8b26a5c66cb298c4734d10bc22678633bfccaa47877e257e323fe95e955118e4'
SEL='NativeSelectedExactActualPzeroHigh4ForR6OnlyDec29';NEW='NativeFiveAfterBothTrueZeroPrivateHighOnExactCurrentNativeR6Dec29'
DONOR='b814d595be85b879579e2478b57fb2dbf383b32437f92eb44d5410fdbcfac605';CAP=134217728
RUNTIME='890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
SEL_FILE='ACTUAL-SELECTED-ONLY-P0-HIGH4-RECEIPT.json';FINAL_FILE='ACTUAL-P0-HIGH4-EXACT-NATIVE-RECEIPT.json'
ALLOWED={'propext','Classical.choice','Quot.sound'}
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def hb(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def true(r,fields):assert all(r.get(k) is True for k in fields),('required true receipt fields',fields)
def valid_schema(s,f=None):
 assert s['actual_module']==SEL and s['actual_original_donor_raw_sha256']==DONOR and re.fullmatch('[0-9a-f]{64}',s['actual_raw_sha256'])
 true(s,['old_current_parent_cold_K','selected_fresh_independent_K','stock_docheck_true','actual_original_donor_full_body_type_levels_equal','std3_only']);assert s['whole_U2_closed'] is False and s['new_official_root_accepted'] is False
 if f is not None:
  assert f['actual_parent']==OLD and f['actual_parent_sha256']==OLD_SHA and f['donor_terminal_raw_sha256']==DONOR and f['actual_changed_path']=='LLR'
  true(f,['other_five_literal_exact','actual_original_donor_full_proof_body_exact','stock_kernel_docheck_true','standard_three_axioms_only','actual_fresh_current_parent_and_selected_and_final_independent_K_exit0','nine_input_closed_count_still_4','no_old_carrier_or_previous_U2_physical_proof_reexecution','dual_remote_custody_and_root_adoption_pending'])
  assert f['ordinary_final_frontend'] is False and f['whole_U2_closed'] is False and f['selected_module']==SEL and f['selected_raw_sha256']==s['actual_raw_sha256'] and f['final_module']==NEW and re.fullmatch('[0-9a-f]{64}',f['final_raw_sha256']) and f['actual_root_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{NEW}.after'
def metrics(d,n):
 q=json.loads((d/(n+'.metrics.json')).read_text());assert q['actual_exit']==0 and q['reason'] is None,(n,q)
def contain(d,n,s):assert s in (d/n).read_text(),('missing actual proof evidence',n,s)
def k(d,n,m):
 metrics(d,n);s=(d/n).read_text();assert 'replaying '+m in s.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',s,re.I)
def ledger(d):
 h={}
 for line in (d/'SHA256SUMS').read_text().splitlines():
  s,n=line.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',s) and P(n).name==n and n not in h and (d/n).is_file() and not (d/n).is_symlink() and hf(d/n)==s;h[n]=s
 return h

def validate_delivery(d):
 h=ledger(d);assert SEL_FILE in h;s=json.loads((d/SEL_FILE).read_text());f=json.loads((d/FINAL_FILE).read_text()) if FINAL_FILE in h else None;valid_schema(s,f)
 assert SEL+'.olean' in h and h[SEL+'.olean']==s['actual_raw_sha256']
 # The selected-only stage has no accepted new official root. Never package a
 # failed generated candidate or any post-receipt unowned files.
 assert (NEW+'.olean' in h)==(f is not None)
 contain(d,'actual-runtime-sha.log','ACTUAL_FIXED_RUNTIME_SHA256 '+RUNTIME)
 assert h['ACTUAL-U2-PA102-VERIFICATION-INDEX.json']=='d30abe2d95ccae2f1b606d7ffbe7f5eddd2c32d15c89d7b3e00d15e6af89765b'
 assert h['SharedR6ExactOriginalPzeroHigh4OnlyAndLiteralOtherFiveDec29.lean']=='0e2d06535b92bd2988550ff1720f9427bb8b9ab17b8e708e2ef78e471a421bdf'
 old=json.loads((d/'R6-FRESH-DERIVED-RESTORE-RECEIPT.json').read_text());assert old['actual_original_root_receipt']['actual_raw_sha256']==OLD_SHA and old['actual_all_member_sha_count']==83 and old['derived_isolated_nine_exact_raw_sha'][OLD]==OLD_SHA
 provider=json.loads((d/'actual-provider-map.json').read_text());assert provider['old227_new3'] is True and provider['new3_actual_independently_K_checked_archive_members_exact'] is True and len(provider['raws'])==230
 assert any(v['sha256']==DONOR for v in provider['raws'])
 for n in ['new-p0-high4-generator-ordinary-strict.log','independent-raw-object-auditor-ordinary-strict.log','selected-original-raw-auditor-strict.log','selected-original-proof-body-exact-metadata.log']:metrics(d,n)
 k(d,'cold-r6-current-native-root-independent-K.log',OLD);k(d,SEL+'.independent-K.log',SEL)
 contain(d,'selected-original-proof-body-exact-metadata.log','ACTUAL_SAVED_SELECTED_ORIGINAL_P0_HIGH4_COMPLETE_THEOREM_BODY_TYPE_LEVELS_EQUAL')
 contain(d,'new-p0-high4-stock-kernel.doCheck.log','STOCK_KERNEL_REPLAY_DO_CHECK_TRUE')
 std=re.findall(r'ACTUAL_TRANSITIVE_P0_HIGH4_ROOT_STD3\s+\[([^\]]*)\]; visited=(\d+)',(d/'new-p0-high4-stock-kernel.doCheck.log').read_text());assert std and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',a))<=ALLOWED and int(z)>0 for a,z in std)
 if f:
  assert h[NEW+'.olean']==f['final_raw_sha256']
  metrics(d,'new-p0-high4-stock-kernel.doCheck.log');metrics(d,'actual-saved-root-and-original-U2-proof-body-exact-metadata.log');k(d,NEW+'.independent-K.log',NEW)
  assert len(std)>=2
  contain(d,'new-p0-high4-stock-kernel.doCheck.log','ONE_REAL_HIGH_CHANGE LLR OTHER_LITERAL_LEAVES_IDENTICAL 5 THREE_STOCK_KERNEL_DOCHECK_TRUE')
  contain(d,'actual-saved-root-and-original-U2-proof-body-exact-metadata.log','INDEPENDENT_OBJECT_COMPARISON_ACTUAL_R6_PARENT_AND_P0_DONOR_EXACT_BODY')
 return h,s,f

def check_archive(a,d,h):
 assert 0<a.stat().st_size<=CAP;seen=set()
 with tarfile.open(a,'r:xz')as t:
  for member in t:
   if member.isdir():assert member.name in ('.','./');continue
   n=member.name.removeprefix('./');assert member.isfile() and P(n).name==n and n not in seen;v=hashlib.file_digest(t.extractfile(member),'sha256').hexdigest();assert v==(hf(d/'SHA256SUMS') if n=='SHA256SUMS' else h[n]);seen.add(n)
 assert seen==set(h)|{'SHA256SUMS'}

def choose(collect=False):
 T=P(os.environ['RUNNER_TEMP']).resolve();d=T/'h3-native-r6-p0-high4-actual-output';D=T/'h3-native-r6-p0-high4-custody-ready';D.mkdir(exist_ok=True)
 if not (d/'SHA256SUMS').is_file():return None
 h,s,f=validate_delivery(d);a=D/('H3-U2-Actual-Native-R6-LLR-Pzero-High4-Exact-Graft-Dec29.tar.xz' if f else 'H3-U2-Actual-Selected-Pzero-High4-R6-Only-Dec29.tar.xz');qpath=D/'RETURN-READY.json'
 if not a.is_file():
  assert collect,'ready archive missing, no publication'
  with tarfile.open(a,'x:xz',preset=4)as t:
   for n in sorted(set(h)|{'SHA256SUMS'}):t.add(d/n,arcname=n)
 check_archive(a,d,h);q={'actual_ready':True,'stage':'final-native-LLR-root' if f else 'actual-selected-only','archive':a.name,'bytes':a.stat().st_size,'sha256':hf(a),'member_count':len(h),'actual_receipt':f or s,'new_official_adoption_pending_remote_custody':True}
 if qpath.exists():assert json.loads(qpath.read_text())==q,('return index differs from actual selected payload',q)
 else:assert collect;qpath.write_text(json.dumps(q,indent=2)+'\n')
 print('ACTUAL_U2_LLR_ACCEPTED_STAGE_PREVALIDATION_ALL_EXACT',q['stage'],a.name,q['bytes'],q['sha256'],flush=True)
 return d,a,q,s,f,h,qpath

def selftest():
 # Synthetic receipt-field rejection only, never receipt of actual proof.
 s={'actual_module':SEL,'actual_original_donor_raw_sha256':DONOR,'actual_raw_sha256':'a'*64,'whole_U2_closed':False,'new_official_root_accepted':False};s.update({k:True for k in ['old_current_parent_cold_K','selected_fresh_independent_K','stock_docheck_true','actual_original_donor_full_body_type_levels_equal','std3_only']});valid_schema(s)
 for key,val in [('selected_fresh_independent_K',False),('actual_original_donor_raw_sha256','0'*64),('whole_U2_closed',True)]:
  try:valid_schema({**s,key:val})
  except AssertionError:pass
  else:raise RuntimeError('invalid synthetic field did not fail closed')
 print('PUBLISHER_SCHEMA_SELFTEST_ONLY_NO_MATH_NO_GIT_PASS')

def main():
 if sys.argv[1:]==['--selftest']:selftest();return
 assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF_NAME']==BRANCH
 if sys.argv[1:]==['--collect']:
  x=choose(True)
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if x is None:f.write('ready=0\n');return
   d,a,q,s,final,h,idx=x;f.write(f'ready=1\narchive={a}\nindex={idx}\n')
  return
 x=choose(False);assert x is not None;d,a,q,s,f,h,idx=x
 if sys.argv[1:]==['--check-only']:return
 assert not sys.argv[1:]
 # Credential only after exact actual acceptance and archive validation.
 token=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180)as r:return json.load(r)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}')from None
 identity=f['final_raw_sha256'] if f else s['actual_raw_sha256'];unique=PREFIX+('U2-Actual-R6-Only-LLR-Pzero-High4-Exact-Native-Five-' if f else 'U2-Actual-Selected-Original-Pzero-High4-For-R6-Only-')+identity+'/'
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head) and api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 entries=[];parts=[]
 def put(n,b):
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs
  back=base64.b64decode(api('GET','/git/blobs/'+gs)['content']);assert back==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs});return gs
 with a.open('rb')as data:
  while b:=data.read(8_000_000):
   n=f'{a.name}.part{len(parts):03d}';gs=put(n,b);parts.append({'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs});print('ACTUAL_U2_LLR_EXACT_ARCHIVE_BLOB_READBACK',n,len(b),hb(b),gs,flush=True)
 assert 1<=len(parts)<=17 and sum(v['bytes']for v in parts)==q['bytes']
 manifest={**q,'actual_selected_receipt':s,'actual_final_receipt':f,'parts':parts,'part_count':len(parts),'member_sha256':h,'sha256sums_sha256':hf(d/'SHA256SUMS'),'prior_actual_R6_parent_commit':'2fa92f80e4de280af18f6b4dffab2bb887347d40','actual_U2_original_donor_commit':'042e37e24964bd816b1a5974f9d60fa7f9063efc'}
 docs={'MANIFEST.json':(json.dumps(manifest,indent=2)+'\n').encode(),'ACTUAL-SELECTED-RECEIPT.json':(d/SEL_FILE).read_bytes(),'ACTUAL-PROOF-RECEIPT.json':(d/(FINAL_FILE if f else SEL_FILE)).read_bytes(),'SHA256SUMS':(f"{q['sha256']}  {a.name}\n"+''.join(f"{v['sha256']}  {v['name']}\n"for v in parts)).encode(),'RESTORE-NATIVE-R6-U2-LLR.txt':('Restore original exact R6 parent with immutable 2fa92f80… / hook a8c50931… . Whole SHA and every member before adding isolated selected raw; add final raw only if independently accepted final receipt above. Original R6 and other branches unchanged. No prior proof rerun. Use actual fixed Lean4.33.1 / Mathlib0df444a… . Then fresh independent leanchecker for new selected and final root.\n').encode()}
 for n,b in docs.items():put(n,b)
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None;tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Save actual exact native R6 pzero high4 literal LLR root' if f else 'Save independently checked original pzero high4 selected transfer only','tree':tree,'parents':[head]})['sha']
 # Durable detached commit ID reported BEFORE nonforce append, including
 # immutable blobs, so a ref collision can recover bytes without proof rerun.
 print('ACTUAL_U2_LLR_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,identity,unique,flush=True)
 assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_U2_LLR_APPEND_COMMIT',rev,head,identity,flush=True)
 whole=hashlib.sha256();size=0
 for x in parts:
  for i in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+x['path'],headers={'Accept-Encoding':'identity'}),timeout=180)as r:b=r.read(x['bytes']+1)
    assert len(b)==x['bytes'] and hb(b)==x['sha256'] and blob(b)==x['git_blob'];break
   except (OSError,AssertionError):
    if i==3:raise
    time.sleep(i+1)
  whole.update(b);size+=len(b);print('ACTUAL_U2_LLR_PUBLIC_IMMUTABLE_PART',x['name'],x['bytes'],x['sha256'],flush=True)
 assert size==q['bytes'] and whole.hexdigest()==q['sha256']
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as r:assert r.read(len(b)+1)==b
 print('ACTUAL_U2_LLR_PUBLIC_WHOLE_ALL_MEMBERS_RECEIPTS_READBACK',rev,unique,size,q['sha256'],identity,bool(f),flush=True)
if __name__=='__main__':main()
