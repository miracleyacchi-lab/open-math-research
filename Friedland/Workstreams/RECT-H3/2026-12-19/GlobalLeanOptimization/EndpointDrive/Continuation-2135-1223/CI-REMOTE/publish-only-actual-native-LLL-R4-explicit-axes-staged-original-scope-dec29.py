#!/usr/bin/env python3
"""Independent final custody gate for actual selected, actual donor and
actual final native LLL stages. No token access before exact prevalidation.
Unique immutable append only; not an official H3 adoption.
"""
import base64,hashlib,json,os,re,struct,sys,tarfile,time,urllib.request,urllib.error,shutil
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219';ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
PARENT='NativeFiveAfterBothSecondLeavesIntegralWide29Sector40OnExactCurrentDec29';PARENT_SHA='a9a62031fa01d4f04b2a4d9281c1a49b779fc71fc338ee0d8fcb58e5de2a5491';SEL='NativeSelectedExactOriginalArbitraryScopeLLLOnlyDec29';FINAL='NativeFiveAfterActualOriginalArbitraryScopeSecondLeftOnExactCurrentDec29';CAP=128*1024*1024
SOURCE_PINS={'SelectOnlyMissingOriginalLLLArbitraryScopeActualNativeDec29.lean':'ad189cd79edcee4623f8f2ff57384f7fff8dd381ea378fab112cf0776b13976d','AuditActualCombinedU2LiteralOriginalLeftDonorDec29.lean':'5de7ecffd1f6b2e0a47325381175932e13219b291f211c0644ba209a0dc0e44d','ActualAcceptedDonorAndOneNativeLLLCallerDec29.lean':'08c3cfb49a443d2cf518330573c2689e73137b1416d268bd02391d404f8bb121','AuditSavedOnlyActualNativeLLLArbitraryScopePaymentsDec29.lean':'1f67ea2b8699ddf06c7c0373f85eb5b4a59cf167df309a86091d67eae2da341f','compose-exact-U2-left-source-with-only-current-native-selected-import-dec29.py':'c67b0f93c1b9b783db4e42c9b46f4c58c1fe683a148d6e485cdbe12721ab92e2','ACTUAL-OLD-ARBITRARY-P-15-ORIGINAL-PROVIDER-AND-LITERAL-CURRENT-LEFT-TAKEOFF.json':'2f74388eafb43ae853b3f34f2703b17adcdd158d5c45376eca412b46b747181e'}
NS='RectangularH3.Backwards107.YearEnd.';DONOR={14:NS+'current_native_second_left_exactly_after_its_original_sector_six_and_four_old_thin_physical_checked_scopes_and_four_late_charges_dec29',10:NS+'current_native_second_left_exactly_after_its_original_sector_six_and_late_original_reduce66_charge90_charge92_charge101_dec29'};SCOPE={14:NS+'NativeCurrentSecondLeftAfterOriginalSectorCheckedAndLateCharge101Dec29',10:NS+'NativeCurrentSecondLeftAfterOriginalSectorSixAndLateCharge101Dec29'}
SOURCEBASE='f24c73d4071efe5f3c9b1f2e079d3b05f64147c8906a4dcb783712df6e82e400';SOURCEEXT={14:'f1f2f3a2066f11a5cc0c0bb4be5c0fbff41eeb9cc5df849c587af7471e77bafc',10:'278d8fabb31dfdf74384acffd13a2103f08a3098c2be338a56fbffdae470bc43'}
COMBINED={(14,PARENT):'c47d4a2e7d0096106bb3a18ff07a16da9fb7c4878eb53ebc1cc507e4d0e9db73',(14,SEL):'9d9f2d152fd2fef8c3ed27a5d39e3c3b344da8788b024f45b0863f9852b86135',(10,PARENT):'d97171bef81e5d3d01ddbc4b935a4fd6bf22adafc213be42c739d9560e037aaa',(10,SEL):'c3c5822c035b0467cd27dac64796b821e3d7b096c6e9252a9761de9bc811b29a'}
def hb(b):return hashlib.sha256(b).hexdigest()
def hf(p):return hashlib.file_digest(p.open('rb'),'sha256').hexdigest()
def blob(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def imports(x):
 assert x[:13]==b'olean\x02\x014.33.1';q=lambda i:struct.unpack_from('<Q',x,i)[0];b=q(80);off=lambda i:q(i)-b;r=off(88);assert x[r+6]==5
 a=off(r+8);assert x[a+7]==246;n=q(a+8);assert n==q(a+16) and n<10000
 def name(p):
  if p==1:return ''
  po=p-b;assert x[po+7]==1;pa=name(q(po+8));s=off(po+16);k=q(s+8)-1;assert x[s+7]==249 and k<10000
  return(pa+'.'if pa else '')+x[s+32:s+32+k].decode()
 return[name(q(off(a+24+8*i)+8))for i in range(n)]
def check_common(r,stage):
 assert r['stage']==stage and r['actual_accepted'] is True and r['actual_route'] in (14,10) and r['actual_parent_module']==PARENT and r['actual_parent_sha256']==PARENT_SHA
 assert r['whole_inputs_closed']==4 and r['whole_U2_closed'] is False and r['whole_H3_closed'] is False and r['no_new_official_adoption_claim'] is True and r['no_original_pzero_IW_FA_BOTH_geometry_replay'] is True
 count=15 if r['actual_route']==14 else 11;assert r['actual_old_original_proof_roots']==count and r['actual_original_fullCI_required_rows']==2*count+2
 return count
def logfile(data,n,exit0=True):
 m=json.loads(data[n+'.metrics.json']);
 if exit0:assert m['actual_exit']==0 and m['reason'] is None
 return data[n].decode()
def checkedK(data,n,module):
 x=logfile(data,n);assert 'replaying '+module in x.splitlines() and not re.search(r'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception',x,re.I)
def raw_info(data,rec,expected_imports=None):
 x=data[rec['module']+'.olean'];assert len(x)==rec['raw_bytes'] and hb(x)==rec['raw_sha256'] and x[:13]==b'olean\x02\x014.33.1'
 if expected_imports is not None:assert imports(x)==expected_imports
 return x
def std(data):
 a=re.findall(r'STD3\s+\[([^\]]*)\]\s+visited=(\d+)',data);assert a and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',s))<={'Quot.sound','Classical.choice','propext'} and int(v)>0 for s,v in a);return len(a)
def validate_stage(q,data,prior):
 stage=q['stage'];r=q['actual_receipt'];count=check_common(r,stage);route=r['actual_route'];directcount=2*count+2
 assert q['actual_accepted'] is True and q['archive']==f'H3-Actual-Native-LLL-Original-ArbitraryScope-{route}-{stage}-Dec29.tar.xz'
 assert json.loads(data['ACTUAL-'+stage.upper()+'-ACCEPTED-RECEIPT.json'])==r
 for n,v in SOURCE_PINS.items():
  if n in data:assert hb(data[n])==v,(n,'actual source pin differs')
 if stage=='selected':
  assert all(k in data for k in ('SelectOnlyMissingOriginalLLLArbitraryScopeActualNativeDec29.lean','ACTUAL-OLD-ARBITRARY-P-15-ORIGINAL-PROVIDER-AND-LITERAL-CURRENT-LEFT-TAKEOFF.json'))
  x=json.loads(data['ACTUAL-THREE-NEW-CORE-ONLY-STRICT-RECEIPT.json']);assert hb(data['ACTUAL-THREE-NEW-CORE-ONLY-STRICT-RECEIPT.json'])=='31573a5f7626cad67b83eb879fd8a76ccfc8cab697ed08c582170146db72ed7a' and len(x['rows'])==3 and r['exact_previous_three_new_core_only_frontend_receipts_source_identical'] is True
  for z in x['rows']:
   assert z['actual_exit']==0 and z['reason'] is None and z['sha256']==SOURCE_PINS[z['source']];logfile(data,z['log'])
  q0=json.loads(data['ACTUAL-CHOSEN-ORIGINAL-PROVIDER-ROUTE.json']);assert q0['route']==route and q0['actual_verified_parent']==PARENT_SHA and len(q0['actual_selected_required_names'])==directcount and q0['actual_candidate_raw_bytes']<=1300000000
  sel=logfile(data,f'selector-route{route}.log');assert f'ACTUAL_LLL_ORIGINAL_SELECT_EXACT_DIRECT_FULLCI_COUNT {directcount}' in sel and len(re.findall(r'^ACTUAL_ORIGINAL_LLL_DIRECT_FULLCI ',sel,re.M))==directcount and 'ACTUAL_EXACT_NATIVE_LLL_PREFLIGHT_PASS' in sel
  axsel=re.findall(r'ACTUAL_LLL_ORIGINAL_ROOTS_STD3\s+\[([^\]]*)\]; visited=(\d+)',sel);assert len(axsel)==1 and all(set(re.findall(r'[A-Za-z_][A-Za-z_.0-9]*',v))<={'Quot.sound','Classical.choice','propext'} and int(z)>0 for v,z in axsel)
  assert 'ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in data['actual-runtime-sha.log'].decode();checkedK(data,'actual-current-native-a9a62031-independent-K.log',PARENT)
  n=r['actual_selected_original_count'];assert type(n)is int and 0<=n<=12000 and r['actual_original_direct_all_fullCI'] is True and r['actual_original_selected_std3_only'] is True and r['new_mathematical_result'] is False
  if n:
   assert r['selected_actual_raw']['module']==SEL and r['selected_independent_K_exit0'] is True and r['no_selected_new_raw_required'] is False and f'ACTUAL_LLL_ORIGINAL_SELECTED_STOCK_REPLAY_DOCHECK_TRUE {n}' in sel;raw_info(data,r['selected_actual_raw'],[PARENT]);checkedK(data,'actual-original-selected-independent-K.log',SEL)
  else:assert r['selected_actual_raw'] is None and r['selected_independent_K_exit0'] is False and r['no_selected_new_raw_required'] is True and 'ACTUAL_LLL_ORIGINAL_SELECTION_ZERO_MISSING_NO_NEW_RAW' in sel and SEL+'.olean' not in data
 elif stage=='donor':
  prev=prior['selected'];assert prev['actual_route']==route and prev['selected_actual_raw']==r['actual_selected_original_raw'];imp=SEL if prev['actual_selected_original_count']else PARENT
  mod=f'NativeActualExactOriginalArbitraryScopeLLLDonor{route}Dec29';assert r['actual_donor']['module']==mod and r['actual_donor_fqn']==DONOR[route] and r['actual_donor_scope']==SCOPE[route] and r['old_theorems_actually_consumed']==count
  assert all(r[k]is True for k in ('ordinary_new_thin_source_strict_exit0','actual_donor_saved_raw_type_and_scope_audit_exit0','actual_donor_independent_K_exit0','actual_original_all_fullCI_and_std3'))
  c=json.loads(data['EXACT-COMBINED-NEW-THIN-SOURCE.json']);assert c['route']==route and c['import_only']==imp and c['module']==mod and c['base_source_sha256']==SOURCEBASE and c['extension_source_sha256']==SOURCEEXT[route] and c['same_exact_U2_source_bodies'] is False and c['only_six_reserved_binder_alpha_renames'] is True and c['alpha_rename_count']==6 and c['alpha_inverse_restores_exact_original_generated_source'] is True and c['original_generated_source_sha256']=='294e0dc339e16b10e7ad30b32e5da78eedd755157ef4b04e2e5ed7276b15e17c' and route==14 and imp==PARENT
  assert hb(data[c['base_source']])==SOURCEBASE and hb(data[c['extension_source']])==SOURCEEXT[route] and hb(data[mod+'.lean'])==COMBINED[(route,imp)]==c['generated_source_sha256']==r['exact_donor_source_sha256']
  def body(n):
   lines=data[n].splitlines(keepends=True);i=0
   while i<len(lines) and lines[i].startswith(b'import '):i+=1
   assert i>0 and lines[i].startswith(b'set_option autoImplicit false') and not any(l.startswith(b'import ') for l in lines[i:])
   return b''.join(lines[i:])
  prior_source=f'import {imp}\n'.encode()+body(c['base_source'])+b'\n'+body(c['extension_source'])
  assert hb(prior_source)=='294e0dc339e16b10e7ad30b32e5da78eedd755157ef4b04e2e5ed7276b15e17c'
  alpha,k=re.subn(rb'\bscoped\b',b'hScope',prior_source)
  assert k==6 and len(alpha)==len(prior_source)==6896 and re.subn(rb'\bhScope\b',b'scoped',alpha)==(prior_source,6)
  assert alpha==data['NativeActualExactOriginalArbitraryScopeLLLDonor14Dec29.alpha-only.lean.txt'] and hb(alpha)=='6f197abb353a3d6060574a025ff1171746833e03fb3b84dedc0e1155e02c6c45'
  repaired,k2=re.subn(rb'\bexact h a b c st ',b'exact @h a b c st ',alpha)
  assert k2==2 and len(repaired)==6898 and repaired.replace(b'exact @h a b c st ',b'exact h a b c st ')==alpha
  assert repaired==data[mod+'.lean']==data['NativeActualExactOriginalArbitraryScopeLLLDonor14Dec29.alpha-and-explicit-axes-only.lean.txt']
  assert c['only_two_observed_implicit_axis_application_repairs'] is True and c['axis_application_repair_count']==2 and c['inverse_axes_repair_restores_alpha_only'] is True and c['prior_alpha_only_source_sha256']==hb(alpha)
  assert hb(data['compose-exact-U2-left-donor-alpha-and-explicit-axes-only-r4-dec29.py'])=='ccd585dc4ded781156a4f2642f81df13872f0a2ecfaf5005a2ef86a32284926b'
  assert hb(data['ACTUAL-R3-DONOR-IMPLICIT-AXES-FAILURE-EXACT-EXCERPT.log'])=='bc2b085290df9d030015206fe1312c0df49f4a50410c3dd411c30038172ec7b2'
  assert hb(data['ACTUAL-R3-FAILURE-AND-R4-EXACT-BINDER-REPAIR-RECEIPT.json'])=='8d6bba791501382905ec4054fd0f4facb5b059189f153c710a9df354992e0589'
  assert hb(data['ACTUAL-EXACT-NATIVE-SECOND-PORT-BINDER-INSPECTION.log'])=='1f1263a4dad1442e49434e446479663469acf80b8f2d728692ef96a02958687a'
  assert hb(data['ReadOnlyExactNativeSecondAndPortBinderInfoDec29.lean'])=='3ac93c2b9d002942b16f05ac43cfe3ba4891b644fc795b78549525fe1502b373'
  assert hb(data['ACTUAL-R2-FAILURE-AND-ALPHA-ONLY-R3-SOURCE-RECEIPT.json'])=='4b2005ea01aea5bbe152312714393f3944f334da81e4375e386ec552fffc626a' and hb(data['ACTUAL-R2-DONOR-FRONTEND-FAILURE-EXACT-EXCERPT.log'])=='ea4f83e1700bd5d116d348fecc533bf4583ed5949fe3e1bfed5fa03b8a9063bd'
  assert hb(data['compose-exact-U2-left-donor-alpha-rename-only-r3-dec29.py'])=='72501d3bdce8f3196eece6fbcad4321ad691851ee3530a25b3ae3b9eb8bdc850'
  assert all(k in data for k in ('ActualAcceptedDonorAndOneNativeLLLCallerDec29.lean','AuditActualCombinedU2LiteralOriginalLeftDonorDec29.lean','compose-exact-U2-left-source-with-only-current-native-selected-import-dec29.py'))
  x=raw_info(data,r['actual_donor']);assert [n for n in imports(x)if n!='Init']==[imp]
  logfile(data,'actual-U2-thin-donor-ordinary-strict.log');checkedK(data,'actual-U2-thin-donor-independent-K.log',mod)
  assert f'INDEPENDENT_SAVED_ACTUAL_U2_LITERAL_FULL12_ARBITRARY_P_DONOR_TYPE_SCOPE_AND_ALL_ORIGINAL_IFFS {route} {7 if route==14 else 6} {DONOR[route]}' in logfile(data,'actual-U2-thin-donor-independent-saved-raw-audit.log')
  stock=logfile(data,'actual-LLL-one-native-stock-kernel.log',False);marker=f'ACTUAL_LLL_DONOR_SEPARATELY_ACCEPTED_TYPE_STD3_ALL_ORIGINAL_FULLCI {PARENT} {count} {DONOR[route]}';assert marker in stock.splitlines();pref=stock.split(marker,1)[0];assert len(re.findall(r'^ACTUAL_LLL_ONLY_ORIGINAL_FULLCI ',pref,re.M))==7+2+directcount and std(pref)==1 and f'ACTUAL_LLL_ONLY_EXACT_ORIGINAL_IFF_DEPENDENCIES {count} STD3' in pref
 elif stage=='final':
  prev=prior['donor'];assert prev['actual_route']==route and prev['actual_donor']==r['actual_donor'] and prev['actual_selected_original_raw']==r['actual_selected_original_raw'] and prev['exact_donor_source_sha256']==r['exact_donor_source_sha256']
  assert r['actual_module']==FINAL and r['actual_changed_literal_path']=='LLL' and r['unchanged_other_five'] is True and r['actual_new_stock_checked_declarations']==3 and r['exact_type']==f'RectangularH3.H3Exact ↔ {NS}{FINAL}.after'
  assert all(r[k]is True for k in ('stock_doCheck_true','std3_only','actual_saved_raw_type_body_and_other_five_independent_audit','fresh_prior_and_final_independent_K_exit0'))
  raw_info(data,{'module':FINAL,'raw_sha256':r['actual_raw_sha256'],'raw_bytes':r['actual_raw_bytes']},[PARENT,r['actual_donor']['module']]);assert all(k in data for k in ('ActualAcceptedDonorAndOneNativeLLLCallerDec29.lean','AuditSavedOnlyActualNativeLLLArbitraryScopePaymentsDec29.lean'))
  st=logfile(data,'actual-LLL-one-native-stock-kernel.log');assert 'ACTUAL_EXACT_CURRENT_NATIVE_LLL_ONLY OTHER_FIVE_LITERAL_IDENTICAL THREE_NEW_STOCK_DOCHECK_TRUE' in st.splitlines() and len(re.findall(r'^ACTUAL_LLL_ONLY_STOCK_DOCHECK_TRUE ',st,re.M))==3 and std(st)==3
  assert 'INDEPENDENT_SAVED_ACTUAL_NATIVE_OLD_ARBITRARY_SCOPE_LLL_ONLY SAME_H3EXACT OTHER_LITERAL_FIVE_IDENTICAL' in logfile(data,'actual-LLL-final-independent-saved-raw-audit.log').splitlines();checkedK(data,'actual-LLL-final-independent-K.log',FINAL)
 else:raise AssertionError('bad stage')
 return r

def validate():
 D=P(os.environ['RUNNER_TEMP'])/'h3-native-current-LLL-arbitrary-scope-accepted';idx=D/'RETURN-READY.json'
 if not idx.exists():return None
 q=json.loads(idx.read_text());assert q['schema']=='H3-NATIVE-LLL-ORIGINAL-SCOPE-STAGED-ACCEPTANCE-DEC29' and q['actual_parent_sha256']==PARENT_SHA and q['whole_inputs_closed']==4 and q['no_whole_input_increment'] is True
 stages=q['actual_stages'];assert 1<=len(stages)<=3 and [x['stage']for x in stages]==['selected','donor','final'][:len(stages)] and sum(x['bytes']for x in stages)<=CAP
 listed={'RETURN-READY.json'}|{x['archive']for x in stages};actualNames={f.name for f in D.iterdir()};assert listed<=actualNames
 if actualNames-listed:print('UNINDEXED_LATER_STAGE_BYTES_IGNORED',sorted(actualNames-listed),flush=True)
 accepted={};rows=[]
 for x in stages:
  a=D/x['archive'];assert P(x['archive']).name==x['archive'] and a.is_file() and not a.is_symlink() and 0<a.stat().st_size==x['bytes']<=CAP and hf(a)==x['sha256'];data={}
  with tarfile.open(a,'r:xz')as t:
   total=0
   for e in t:
    assert e.isfile() and P(e.name).name==e.name and e.name not in data and 0<=e.size<=CAP
    total+=e.size;assert total<=600*1024*1024
    data[e.name]=t.extractfile(e).read()
  ledger={}
  for l in data['SHA256SUMS'].decode().splitlines():
   v,k=l.split('  ',1);assert re.fullmatch('[0-9a-f]{64}',v) and k not in ledger;ledger[k]=v
  assert len(data)==x['all_members_count'] and set(data)==set(ledger)|{'SHA256SUMS'} and all(hb(data[k])==v for k,v in ledger.items())
  r=validate_stage(x,data,accepted);accepted[x['stage']]=r;rows.append((x,a,ledger,hb(data['SHA256SUMS'])))
  print('ACTUAL_LLL_STAGE_PREVALIDATED',x['stage'],x['sha256'],x['bytes'],flush=True)
  del data
 return D,idx,q,rows

def selftest():
 r={'stage':'selected','actual_accepted':True,'actual_route':14,'actual_old_original_proof_roots':15,'actual_original_fullCI_required_rows':32,'actual_parent_module':PARENT,'actual_parent_sha256':PARENT_SHA,'whole_inputs_closed':4,'whole_U2_closed':False,'whole_H3_closed':False,'no_new_official_adoption_claim':True,'no_original_pzero_IW_FA_BOTH_geometry_replay':True};assert check_common(r,'selected')==15
 for k,v in [('actual_parent_sha256','a'*64),('whole_U2_closed',True),('actual_old_original_proof_roots',11),('actual_original_fullCI_required_rows',24),('actual_accepted',False)]:
  t={**r,k:v}
  try:check_common(t,'selected')
  except AssertionError:continue
  raise AssertionError('synthetic schema negative was not rejected '+k)
 print('SOURCE_ONLY_PUBLISHER_SCHEMA_TEST_OK; NO_ACTUAL_PROOF_OR_TOKEN',flush=True)

def main():
 if '--selftest'in sys.argv:selftest();return
 actual=validate()
 if '--collect'in sys.argv:
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if actual is None:f.write('ready=0\n');return
   # Artifact fallback includes only independently prevalidated indexed
   # exact files; an interrupted later archive/index cannot hide earlier.
   root,idx,q,stages=actual;subset=P(os.environ['RUNNER_TEMP'])/'h3-native-current-LLL-indexed-accepted-artifact';subset.mkdir(exist_ok=False)
   for p0 in [idx]+[a for _,a,_,_ in stages]:
    target=subset/p0.name;os.link(p0,target);assert hf(target)==hf(p0)
   f.write('ready=1\naccepted_dir='+str(subset)+'\n')
  return
 if actual is None:raise RuntimeError('no actual accepted stage')
 if '--check-only'in sys.argv:return
 D,idx,q,stages=actual;run=os.environ['GITHUB_RUN_ID'];assert re.fullmatch('[0-9]+',run)
 identity=stages[-1][0]['sha256'];route=stages[-1][0]['actual_receipt']['actual_route'];unique=ROOT+f'Actual-Native-LLL-Original-ArbitraryScope-{route}-{run}-{identity}/'
 # Only now, after independently verified actual archive and proof receipts.
 tok=os.environ['GH_TOKEN'];API='https://api.github.com/repos/'+REPO;RAW='https://raw.githubusercontent.com/'+REPO+'/'
 def api(method,path,data=None,allow404=False):
  req=urllib.request.Request(API+path,method=method,data=None if data is None else json.dumps(data,separators=(',',':')).encode(),headers={'Authorization':'Bearer '+tok,'Accept':'application/vnd.github+json','X-GitHub-Api-Version':'2022-11-28','Content-Type':'application/json'})
  try:
   with urllib.request.urlopen(req,timeout=180)as resp:return json.load(resp)
  except urllib.error.HTTPError as e:
   if allow404 and e.code==404:return None
   raise RuntimeError(f'GitHub API {method} {path}: HTTP {e.code}')from None
 entries=[];manifest=[];head=api('GET','/git/ref/heads/'+BRANCH)['object']['sha'];assert re.fullmatch('[0-9a-f]{40}',head) and api('GET','/contents/'+unique.rstrip('/')+'?ref='+head,allow404=True)is None
 def put(n,b):
  gs=blob(b);assert api('POST','/git/blobs',{'content':base64.b64encode(b).decode(),'encoding':'base64'})['sha']==gs;assert base64.b64decode(api('GET','/git/blobs/'+gs)['content'])==b
  entries.append({'path':unique+n,'mode':'100644','type':'blob','sha':gs});return gs
 for x,a,ledger,ls in stages:
  parts=[]
  with a.open('rb')as f:
   while b:=f.read(8_000_000):
    n=a.name+f'.part{len(parts):03d}';gs=put(n,b);parts.append({'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs});print('ACTUAL_LLL_IMMUTABLE_BLOB',n,len(b),hb(b),gs,flush=True)
  assert 1<=len(parts)<=17 and sum(p['bytes']for p in parts)==x['bytes'];manifest.append({**x,'parts':parts,'member_sha256':ledger,'sha256sums_sha256':ls})
 docs={'MANIFEST.json':(json.dumps({'schema':q['schema'],'actual_parent_sha256':PARENT_SHA,'whole_inputs_closed':4,'no_whole_input_increment':True,'actual_verified_stages':manifest,'official_adoption_pending_root_dual_readback': True},indent=2)+'\n').encode(),'RETURN-READY.json':idx.read_bytes()}
 for n,b in docs.items():put(n,b)
 # Serial branch CAS; never force. If actual branch moved, preserve detached
 # commit & exact printed blobs for root's safe recovery, do not recalculate.
 assert api('GET','/git/ref/heads/'+BRANCH)['object']['sha']==head
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Preserve actual original-scope native LLL verified stages only','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_LLL_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,unique,flush=True);assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_LLL_APPEND_COMMIT',rev,head,unique,flush=True)
 for x in manifest:
  hh=hashlib.sha256();z=0
  for p in x['parts']:
   for i in range(4):
    try:
     with urllib.request.urlopen(urllib.request.Request(RAW+rev+'/'+p['path'],headers={'Accept-Encoding':'identity'}),timeout=180)as f:b=f.read(p['bytes']+1)
     assert len(b)==p['bytes'] and hb(b)==p['sha256'] and blob(b)==p['git_blob'];break
    except (OSError,AssertionError):
     if i==3:raise
     time.sleep(i+1)
   hh.update(b);z+=len(b)
  assert z==x['bytes'] and hh.hexdigest()==x['sha256'];print('ACTUAL_LLL_PUBLIC_STAGE_WHOLE_READBACK',x['stage'],z,x['sha256'],flush=True)
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as f:assert f.read(len(b)+1)==b
 print('ACTUAL_LLL_ALL_PUBLIC_VERIFIED_STAGES',rev,unique,len(manifest),flush=True)
if __name__=='__main__':main()
