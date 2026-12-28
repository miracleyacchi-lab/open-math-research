#!/usr/bin/env python3
"""Publish *only* actual R6 independently K-checked carrier or final proof.
Git token read only after exact accepted raw, logs, manifest and archive validate.
No proof execution, no force, no secret logging, one append-only ref.
"""
import base64,hashlib,json,os,pathlib,re,sys,tarfile,time,urllib.request,urllib.error
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research'
BRANCH='research/rect-h3-global-lean-plan-20261219'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
CARRIER='H3SevenOriginalNativeStagesActualCheckedCarrierDec28'
FINAL='NativeFiveAfterActualExternalWholeFirst133OnExactVerifiedCurrentNativeRootDec28'
CAP=134217728
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def hb(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def bits(o,keys):
 assert all(o[k] is True for k in keys),('missing required true receipt keys',[k for k in keys if o.get(k) is not True])
def validate_carrier_schema(r):
 assert r['module']==CARRIER and re.fullmatch('[0-9a-f]{64}',r['actual_carrier_sha256'])
 assert r['actual_carrier_bytes']>0
 assert r['actual_raw_retained_original_declarations']==3449 and r['actual_original_proof_body_audit_aliases']==6 and r['actual_dropped_original_duplicates']==51 and r['actual_derived_empty_shims']==7
 bits(r,['generator_ordinary_strict','stock_doCheck_true','actual_saved_raw_all_retained_original_full_metadata_and_6_original_proof_bodies_exact','actual_seven_empty_shim_all_metadata_verified','standard_three_axioms_only','independent_leanchecker_actual_exit0','original_native_stage_raw_unchanged'])
 assert r['official_first_only_closed'] is False and r['original_native_FA_replay'] is False
 bits(r,['actual_previous_R5_stock_pass_indK_unstarted_raw_unreturned_recovery_only','actual_R5_exact_pure_strict_reused'])
 assert r['actual_previous_R5_diagnostic_sha256']=='6dea6c8171c821272a809c4b6a385bc5ee04e3f492c18a1dd824d08bb1e1e99e'
 assert all(re.fullmatch('[0-9a-f]{64}',v) for v in r['actual_shim_hashes'].values())
 assert set(r['actual_shim_hashes'])=={f'OriginalCanonicalNative1171RecheckedOnCompatibleExternalOriginalThirdAndFifthStage{i:02d}Dec28' for i in range(1,8)}
def metrics(D,n):
 m=json.loads((D/(n+'.metrics.json')).read_text());assert m['actual_exit']==0 and m['reason'] is None,(n,m)
def exact_line(D,n,line):
 assert line in (D/n).read_text().splitlines(),('missing actual exact marker',n,line)
def contains(D,n,fragment):
 assert fragment in (D/n).read_text(),('missing actual actual marker',n,fragment)
def no_bad_K(D,n):
 assert not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',(D/n).read_text(),re.I),n
def carrier_valid(D):
 r=json.loads((D/'carrier-receipt.json').read_text());validate_carrier_schema(r)
 assert r['capsule_commit']==os.environ['CAPSULE_COMMIT']
 p=D/(CARRIER+'.olean');assert hf(p)==r['actual_carrier_sha256'] and p.stat().st_size==r['actual_carrier_bytes']
 for n,s in r['actual_shim_hashes'].items():assert hf(D/(n+'.olean'))==s
 rawHeader=json.loads((D/'actual-carrier-and-all-seven-raw-shims-only.json').read_text())
 bits(rawHeader,['carrier_3455_actual_decl_names_exact_original_3449_plus_6_aliases','all_seven_shims_empty_exact_single_import','all_original_stage_names_unique_and_51_dropped_exact'])
 assert rawHeader['actual_carrier_sha256']==r['actual_carrier_sha256'] and rawHeader['actual_shim_hashes']==r['actual_shim_hashes']
 assert rawHeader['actual_carrier_bytes']==r['actual_carrier_bytes']
 assert len(rawHeader['original_native_stage_sha_unchanged'])==7
 contains(D,'actual-carrier-raw-only-header.log','ACTUAL_CARRIER_RAW_ONLY_ALL_3449_ORIGINAL_NAMES_AND_6_ALIASES_AND_SEVEN_EMPTY_SHIMS_EXACT')

 for n in ['actual-native-carrier-stock-doCheck.log','actual-carrier-full-saved-metadata.log','actual-native-carrier-independent-K.log']:
  metrics(D,n)
 for n in ['H3SevenOriginalNativeStagesActualCheckedCarrierDec28','AuditSavedNativeCarrierAllRetainedBodiesAndSevenEmptyShimsMetadataOnlyDec28','DirectOriginalFirstOnActualCheckedSevenStageShimsExactLiteralReapplicationDec28R5']:
  metrics(D,n+'.log')
 exact_line(D,'actual-runtime-sha.log','ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235')
 contains(D,'actual-native-carrier-stock-doCheck.log','ACTUAL_STOCK_CHECKED_NATIVE_CARRIER_3449_RETAINED_6_ORIGINAL_PROOF_BODY_AUDIT_51_DUPLICATES_7_EMPTY_TRANSPORT_SHIMS_READY_FOR_FRESH_INDEPENDENT_K')
 contains(D,'actual-native-carrier-stock-doCheck.log','ACTUAL_TRANSITIVE_CHANGED_NATIVE_CARRIER_STD3')
 assert (D/'actual-native-carrier-stock-doCheck.log').read_text().count('ACTUAL_ORIGINAL_DUPLICATE_THEOREM_BODY_STOCK_DOCHECK_TRUE\t')==6
 contains(D,'actual-carrier-full-saved-metadata.log','ACTUAL_SAVED_CARRIER_ALL_3449_ORIGINAL_FULL_METADATA_IDENTICAL_6_ORIGINAL_PROOF_BODIES_EXACT_51_DROPPED_7_EMPTY_SHIM_FIELDS_COMPLETE_NO_NEW_PROOF_REPLAY')
 exact_line(D,'actual-native-carrier-independent-K.log','replaying '+CARRIER)
 no_bad_K(D,'actual-native-carrier-independent-K.log')
 return r
def final_valid(D,cr):
 r=json.loads((D/'receipt.json').read_text());assert r['module']==FINAL and r['capsule_commit']==os.environ['CAPSULE_COMMIT']
 bits(r,['generator_ordinary_strict','stock_doCheck_true','actual_saved_raw_exact_type_body_and_five_unchanged','standard_three_axioms_only','independent_leanchecker_actual_exit0','official_first_only_closed','actual_current_eighth_literal_type_body_preserved','actual_carrier_retained_3449_and_independent_K','actual_seven_empty_shims_verified'])
 assert r['actual_checked_native_carrier_sha256']==cr['actual_carrier_sha256']
 assert r['actual_final_header_DAG_old_minus_only_intentional_stage_collapse_plus_carrier'] is True
 finalHeader=json.loads((D/'actual-carrier-and-shim-final-header.json').read_text())
 bits(finalHeader,['actual_terminal_stage07_reachable','only_added_header_is_actual_carrier','no_nonstage_original_module_lost','unchanged_original_stage08_and_downstream'])
 assert finalHeader['actual_carrier_sha256']==cr['actual_carrier_sha256']
 assert set(finalHeader['actual_reachable_shims'])|set(finalHeader['intentionally_collapsed_stage_names_only'])==set(cr['actual_shim_hashes'])
 assert not set(finalHeader['actual_reachable_shims'])&set(finalHeader['intentionally_collapsed_stage_names_only'])
 contains(D,'actual-carrier-final-header-graph-r6.log','ACTUAL_FINAL_DERIVED_HEADER_GRAPH_EXACT_OLD_MINUS_ONLY_INTENTIONALLY_COLLAPSED_STAGES_PLUS_CARRIER')

 assert r['ordinary_final_frontend'] is False and r['foreign_Root133_imported'] is False and r['old_first_proof_recomputed'] is False and r['native_FA_proof_replay'] is False
 raw=D/(FINAL+'.olean');assert raw.stat().st_size==r['actual_raw_bytes'] and hf(raw)==r['actual_raw_sha256']
 assert r['actual_parent']=='NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28'
 assert r['optional_new_caps'] is False
 for n in ['stock-doCheck-and-exact-type-axioms.log','independent-leanchecker.log','saved-raw-exact-type-body.log']:metrics(D,n)
 for m in ['ACTUAL_NATIVE_FIRST_ONLY_AUDIT_ORIGINAL_TYPE_BODY_OTHER_FIVE_EXACT','ACTUAL_TRANSITIVE_FIVE_ROOT_STD3','ACTUAL_CURRENT_ORIGINAL_EIGHTH_LITERAL_EIGHT_DECLARATIONS_TYPE_BODY_EXACT_REAPPLIED_ON_PRE_EIGHTH_NATIVE_BASELINE']:
  contains(D,'stock-doCheck-and-exact-type-axioms.log',m)
 if r['optional_new_caps']:contains(D,'stock-doCheck-and-exact-type-axioms.log','ACTUAL_CAP_A949_B5618_NATIVE_INFINITE_AND_FC_EXPR_UNCHANGED')
 contains(D,'saved-raw-exact-type-body.log','ACTUAL_SAVED_RAW_EXACT_FIRST_BODY_EIGHTH_BODY_ALL_OTHER_FIVE_LITERAL_SLOTS_PARENT '+r['actual_parent'])
 exact_line(D,'independent-leanchecker.log','replaying '+FINAL);no_bad_K(D,'independent-leanchecker.log')
 return r
def choose(work):
 assert work.parent==P(os.environ['RUNNER_TEMP']).resolve() and work.name.startswith('h3-u1-exact-first-native-reverse.')
 i=json.loads((work/'ACTUAL_ACCEPTED_ARTIFACT_INDEX.json').read_text());a=P(i['archive']).resolve();assert a.parent==work
 final=(work/'ACTUAL_FINAL_READY').is_file() and (work/'ACTUAL_FINAL_READY').read_text().strip()=='actual-final-ready'
 if final:
  assert a.name=='H3-Actual-Original-First133-And-The-Exact-Verified-Native-Five-Remaining-Dec28.tar.xz'
  D=work/'actual-result'
 else:
  assert a.name=='H3-Actual-Native-Seven-Stage-3449-Exact-Checked-Carrier-Only-Dec28.tar.xz'
  D=work/'carrier-result'
 assert 0<i['bytes']<=CAP and a.stat().st_size==i['bytes'] and hf(a)==i['sha256']
 return i,a,D,final
def members(D,a):
 h={}
 for l in (D/'SHA256SUMS').read_text().splitlines():
  dig,n=l.split('  ',1);n=n.removeprefix('./');assert re.fullmatch('[0-9a-f]{64}',dig) and P(n).name==n and n not in h;assert hf(D/n)==dig;h[n]=dig
 assert set(h)=={p.name for p in D.iterdir() if p.is_file() and p.name!='SHA256SUMS'}
 with tarfile.open(a,'r:xz') as t:
  got=set()
  for m in t:
   if m.isdir():assert m.name in ('.','./');continue
   n=m.name.removeprefix('./');assert m.isfile() and P(n).name==n and n not in got
   actual=hashlib.file_digest(t.extractfile(m),'sha256').hexdigest();assert actual==(hf(D/'SHA256SUMS') if n=='SHA256SUMS' else h[n]);got.add(n)
  assert got==set(h)|{'SHA256SUMS'}
 return h
def selftest():
 # Schema test, not a theorem or fabricated acceptance. This never calls Git.
 r={'module':CARRIER,'actual_carrier_sha256':'a'*64,'actual_carrier_bytes':7,'actual_raw_retained_original_declarations':3449,'actual_original_proof_body_audit_aliases':6,'actual_dropped_original_duplicates':51,'actual_derived_empty_shims':7,'official_first_only_closed':False,'original_native_FA_replay':False,'actual_shim_hashes':{f'OriginalCanonicalNative1171RecheckedOnCompatibleExternalOriginalThirdAndFifthStage{i:02d}Dec28':'b'*64 for i in range(1,8)}}
 r.update({k:True for k in ['generator_ordinary_strict','stock_doCheck_true','actual_saved_raw_all_retained_original_full_metadata_and_6_original_proof_bodies_exact','actual_seven_empty_shim_all_metadata_verified','standard_three_axioms_only','independent_leanchecker_actual_exit0','original_native_stage_raw_unchanged']})
 r['actual_previous_R5_stock_pass_indK_unstarted_raw_unreturned_recovery_only']=True;r['actual_R5_exact_pure_strict_reused']=True;r['actual_previous_R5_diagnostic_sha256']='6dea6c8171c821272a809c4b6a385bc5ee04e3f492c18a1dd824d08bb1e1e99e'
 validate_carrier_schema(r)
 for k,v in [('actual_raw_retained_original_declarations',3450),('official_first_only_closed',True),('independent_leanchecker_actual_exit0',False)]:
  q={**r,k:v}
  try:validate_carrier_schema(q)
  except AssertionError:pass
  else:raise RuntimeError('publisher schema accepted false synthetic field')
 print('PUBLISHER_SCHEMA_SELFTEST_ONLY_NO_MATH_NO_GIT_PASS')
def main():
 if sys.argv[1:]==['--selftest']:selftest();return
 assert os.environ['GITHUB_REPOSITORY']==REPO and os.environ['GITHUB_REF_NAME']==BRANCH
 w=P((P(os.environ['RUNNER_TEMP'])/'h3-u1-actual-first-reverse-result-dir.txt').read_text().strip()).resolve()
 i,a,D,final=choose(w);cr=carrier_valid(D);r=final_valid(D,cr) if final else cr;h=members(D,a)
 size=a.stat().st_size;whole=hf(a);identity=r['actual_raw_sha256'] if final else cr['actual_carrier_sha256'];assert re.fullmatch('[0-9a-f]{64}',identity)
 print('ACTUAL_R6_PUBLISHER_PREVALIDATION_ALL_EXACT',r['module'],size,whole,identity,final,flush=True)
 if sys.argv[1:]==['--check-only']:return
 assert not sys.argv[1:]
 # Credential is accessed only after exact accepted receipt/archive validated.
 token=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180) as f:return json.load(f)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}') from None
 unique=PREFIX+('U1-Closed133-Actual-Native-Five-With-Checked-Carrier-' if final else 'U1-Actual-Checked-Seven-Native-Stage-Carrier-Only-')+identity+'/'
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head)
 assert api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True) is None,'immutable actual archive path already exists'
 entries=[];parts=[]
 with a.open('rb') as f:
  while b:=f.read(8_000_000):
   n=f'{a.name}.part{len(parts):03d}';p=unique+n;sha=hb(b);gs=blob(b)
   assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs
   back=base64.b64decode(api('GET','/git/blobs/'+gs)['content']);assert len(back)==len(b) and back==b and hb(back)==sha
   entries.append({'path':p,'mode':'100644','type':'blob','sha':gs});parts.append({'name':n,'path':p,'bytes':len(b),'sha256':sha,'git_blob':gs})
   print('ACTUAL_R6_EXACT_ARCHIVE_BLOB_READBACK',n,len(b),sha,gs,flush=True)
 assert 1<=len(parts)<=17 and sum(x['bytes'] for x in parts)==size
 manifest={'actual_selected_receipt':r,'actual_carrier_receipt':cr,'official_first_only_closed':final,'archive':a.name,'archive_sha256':whole,'archive_bytes':size,'part_count':len(parts),'parts':parts,'member_sha256':h,'sha256sums_sha256':hf(D/'SHA256SUMS'),'original_user_public_parent_commit':'0dea14bd45753637940568e325559924c68e810b'}
 docs={'MANIFEST.json':(json.dumps(manifest,indent=2)+'\n').encode(),'SHA256SUMS':(f'{whole}  {a.name}\n'+''.join(f"{x['sha256']}  {x['name']}\n" for x in parts)).encode(),'ACTUAL-PROOF-RECEIPT.json':(D/('receipt.json' if final else 'carrier-receipt.json')).read_bytes(),'ACTUAL-CARRIER-RECEIPT.json':(D/'carrier-receipt.json').read_bytes()}
 for n,b in docs.items():
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs;assert base64.b64decode(api('GET','/git/blobs/'+gs)['content'])==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs})
 head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True) is None
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha']
 rev=api('POST','/git/commits',{'message':'Save actual independently checked U1 native first-only root and exact carrier' if final else 'Save actual independently checked original seven-stage native carrier only; no official first closure','tree':tree,'parents':[head]})['sha']
 assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_R6_APPEND_COMMIT',rev,head,identity,final,flush=True)
 hh=hashlib.sha256();total=0
 for x in parts:
  for attempt in range(4):
   try:
    with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+x['path'],headers={'Accept-Encoding':'identity'}),timeout=180) as f:b=f.read(x['bytes']+1)
    assert len(b)==x['bytes'] and hb(b)==x['sha256'] and blob(b)==x['git_blob'];break
   except (OSError,AssertionError):
    if attempt==3:raise
    time.sleep(1+attempt*2)
  hh.update(b);total+=len(b);print('ACTUAL_R6_PUBLIC_IMMUTABLE_PART',x['name'],x['bytes'],x['sha256'],flush=True)
 assert total==size and hh.hexdigest()==whole
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120) as f:back=f.read(len(b)+1)
  assert back==b
 print('ACTUAL_R6_PUBLIC_WHOLE_ALL_MEMBERS_AND_RECEIPTS_READBACK',rev,unique,size,whole,identity,final,flush=True)
if __name__=='__main__':main()
