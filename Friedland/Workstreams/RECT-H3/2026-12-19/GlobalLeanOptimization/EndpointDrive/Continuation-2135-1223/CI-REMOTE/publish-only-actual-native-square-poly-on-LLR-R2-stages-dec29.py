#!/usr/bin/env python3
"""Independent final custody gate for actual square/poly donor and
actual final native LLL stages. No token access before exact prevalidation.
Unique immutable append only; not an official H3 adoption.
"""
import base64,hashlib,json,os,re,struct,sys,tarfile,time,urllib.request,urllib.error,shutil
from pathlib import Path as P
REPO='miracleyacchi-lab/open-math-research';BRANCH='research/rect-h3-global-lean-plan-20261219';ROOT='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/Returns/'
ANCHOR='NativeFiveAfterActualOriginalArbitraryScopeSecondLeftOnExactCurrentDec29'
PARENT='NativeFiveAfterActualOriginalSecondHighRightSevenThrough184Width3499Dec29'
ANCHOR_SHA='53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c'
PARENT_SHA='0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89'
DONOR='ActualOriginalSecondAnyScopeSquareAndDedicatedExactGuardAfterCurrentNativeDec29'
DONOR_FQN='RectangularH3.Backwards107.YearEnd.actual_original_second_square_and_dedicated_cuts_for_any_scope_dec29'
SCOPE='RectangularH3.Backwards107.YearEnd.NativeSecondAfterExactOldSquareAndDedicatedScopeDec29'
FINAL='NativeFiveAfterActualOriginalSquareAndDedicatedSecondLeftOnActualHighRight184Dec29'
SRC_SHA='6213008c31011baadf18616728f9fd797ea90ff9454d07497b6eabec915b6b49'
SCHEMA='H3-ACTUAL-NATIVE-SQUARE-POLY-LLL-STAGED-DEC29'
CAP=128*1024*1024
SOURCE_PINS={'ActualOriginalSecondAnyScopeSquareAndDedicatedExactGuardAfterCurrentNativeDec29.lean': '6213008c31011baadf18616728f9fd797ea90ff9454d07497b6eabec915b6b49', 'ActualAcceptedSquarePolyDonorAndOnlyCurrentNativeLLLGraftDec29.lean': '14b01249911525c5d202b7a5c0d3062a0a54adf61a5129df115009964eebc5c6', 'AuditActualSquarePolyDonorAndCurrentNativeLLLDec29.lean': '555fd58e61cc53f8a91137620e8316b0a5e0d90ced12706e45bee64817bace3b', 'EXACT-SQUARE-POLY-ORIGINAL-FULLCI-PINS.json': '43df5c00537a4e99c76dfc85aabe33bc2b74324ac3443984916a15398ea98a4e', 'ACTUAL-OLD-SQUARE-AND-DEDICATED-ORIGINAL-PROVIDER-METADATA.json': 'abe628b3d362a9b07dda7071a907acabfa855283716df3e16a1ed408a81288ae', 'ACTUAL-NEW-TWO-CORE-ONLY-FRONTEND-STRICT-RECEIPT.json': '464ec5335659c5454cc2cbc5ea6aa9fb13239e0d1486e276589da31e823b55db', 'prepare-exact-square-poly-original-provider-rows-no-replay-dec29.py': '3fcde8c76b362d85e507e74a9c322482462769ef586e6b243097342449c8ea62', 'restore-actual-native-R4T-LLL-final-and-donor-over-cold14-dec29.py': 'd328ada0d1be4e9bd2ec097f3e6d31cf8a41ac4738495aee188b1ef9980f0f70', 'run-native-square-poly-only-on-actual-LLR-0bbad5ed-dec29.sh': '5beafa44d1d80f843517f12f3baba5a3d75d55bd878b173ad7d8a873ea64b936', 'pack-actual-square-poly-on-LLR-stages-dec29.py': 'c859b634cd66674e5a4a0d6a7afd613ec07dcf17cea0dbaf350cdd7eb0a6ee4f', 'GateActualSequentialSiblingChangesForSquarePolyDec29.lean': 'c6651ac607448d2928c2d38144c245d919e8f8398c636d2d29aeaa0ac0c22a4d', 'ACTUAL-LLR-REBASED-THREE-CORE-ONLY-STRICT-RECEIPT.json': 'd36d933b8a5ca5e8027c6bcc9391dd59bb0322119816deca820b5ae09dfc0dfb', 'verify-current-adopted-LLR-parent-before-square-poly-dec29.py': '9c25aef49cda42ed97d0db4a1cd1d7b65b3265c0c3cacac02090a6e5e3baf2bd'}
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
def check_common(r,stage):
 assert r['stage']==stage and r['actual_accepted'] is True and r['actual_parent_module']==PARENT and r['actual_parent_sha256']==PARENT_SHA and r['whole_inputs_closed']==4 and r['whole_U2_closed'] is False and r['whole_H3_closed'] is False and r['no_new_whole_input_increment'] is True
 assert r['no_replay_original_15_old_proofs_or_prior_R4T_K'] is True and r['actual_old_square_and_dedicated_proof_roots']==2 and r['actual_new_original_fullCI_rows']==5 and r['actual_prior_original_fullCI_rows']==3
 assert r['actual_new_original_provider_selection_required'] is False and r['actual_donor_fqn']==DONOR_FQN and r['actual_new_scope']==SCOPE and r['actual_donor_source_sha256']==SRC_SHA and r['actual_donor']['module']==DONOR and r['actual_anchor_sha256']==ANCHOR_SHA
 assert all(r[x]is True for x in ('ordinary_strict_exit0','donor_saved_raw_type_scope_audit_exit0','donor_independent_K_exit0','actual_original_fullCI_and_std3','actual_rebased_source_only_core_receipts','actual_accepted_parent_LLR_only_preserved'))
def validate_stage(q,data,prior):
 stage=q['stage'];r=q['actual_receipt'];check_common(r,stage)
 assert q['actual_accepted'] is True and q['archive']==f'H3-Actual-Native-Square-Poly-LLL-0bbad5ed-{stage}-Dec29.tar.xz'
 assert json.loads(data['ACTUAL-'+stage.upper()+'-ACCEPTED-RECEIPT.json'])==r
 assert all(hb(data[n])==s for n,s in SOURCE_PINS.items())
 p=json.loads(data['ACTUAL-CURRENT-NATIVE-LLL-R4T-FRESH-RAW-RESTORE-RECEIPT.json'])
 assert p['Git']=='d70fbd769c25bbfdc8f3d2bd20f28c183fe5f3ef' and p['manifest_sha256']=='1fc26ec26886c7e7e3bdaaa604063c9785358175a2e8610ab892d98430f1e498'
 assert p['actual_new_raws'][ANCHOR]==ANCHOR_SHA and p['actual_new_raws']['NativeActualExactOriginalArbitraryScopeLLLDonor14Dec29']=='87a12d245377e2acf9890a25e64bb7ecf8887a93cd108cb7be8e947c3ff8920d'
 assert p['old_proof_replay'] is False and p['fresh_old_K_replayed'] is False and p['actual_previous_final_saved_raw_audit_and_K_receipts_validated'] is True
 llr=json.loads(data['ACTUAL-NEWER-PARENT-RESTORE-RECEIPT.json']);lr=json.loads(data['ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json'])
 assert hb(data['ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json'])=='0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a'
 assert llr['actual_root']==lr and llr['actual_previous_parent_sha']==ANCHOR_SHA and llr['actual_new_raws'][PARENT+'.olean']==PARENT_SHA and len(llr['actual_new_raws'])==7 and llr['raw_proof_replay'] is False and llr['old_K_replayed'] is False
 assert lr['actual_module']==PARENT and lr['raw_sha256']==PARENT_SHA and lr['actual_accepted'] is True and lr['changed_path']=='LLR' and lr['other_five_literal_identical'] is True and lr['independent_K_exit0'] is True and lr['std3_only'] is True
 assert llr['actual_publisher_git']=='4e9b55cba223dd83bfde10a4c019e287e17762d8'
 assert 'ACTUAL_SQPOLY_REBASE_GATE_ORIGINAL_LLL_LITERAL_5_IDENTICAL_LLR_ONLY_EXACT_ROOT_STEP' in logfile(data,'actual-LLR-parent-independent-metadata-gate.log').splitlines()
 assert all(PARENT_SHA in data[x].decode() for x in ['actual-current-native-latest-guard-pre-donor.log','actual-current-native-latest-guard-pre-graft.log'])
 q0=json.loads(data['EXACT-RAW-PROVIDER-PATH-REBASE-RECEIPT.json']);assert q0['new_original_direct_rows']==5 and q0['prior_original_direct_rows']==3 and q0['expected_selected_raw_needed']==0 and q0['actual_selected_raw_count'] is None and q0['actual_constantinfo_still_required'] is True
 pin=json.loads(data['EXACT-SQUARE-POLY-ORIGINAL-FULLCI-PINS.json']);assert pin['actual_parent_raw_sha256']==ANCHOR_SHA
 assert q0['original_compatibility_archive_sha256']==pin['original_accepted_route14_receipt_sha256']=='8647783271382fcb8842d75d5f2d9c2985c98d2f744d7deb365a839afe795aea'
 rr=q0['actual_raw_module_paths'];assert len(rr)==6 and len(pin['exact_original_providers'])==6
 expected=[]
 for a,b in zip(rr,pin['exact_original_providers']):
  assert all(a[k]==v for k,v in b.items()) and a['native_and_original_primary_identical'] is True
  for n in a['exact_direct_names']:expected.append(f"{a['original_exact_path']}\t{a['module']}\t{n}")
 assert expected==data['exact-original-fullCI.tsv'].decode().splitlines() and len(expected)==8
 assert data['exact-new-five-original-fullCI.tsv'].decode().splitlines()==[s for s in expected if s.split('\t')[1] in ('Second43','SquareEnd43','PolyRoot47')]
 assert 'ACTUAL_FIXED_RUNTIME_SHA256 890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235' in data['actual-runtime-sha.log'].decode()
 stock=logfile(data,'actual-square-poly-stock-kernel.log',stage=='final');marker='ACTUAL_SQUARE_POLY_DONOR_ACCEPTED_EXACT_8_ORIGINAL_FULLCI_STD3';assert marker in stock.splitlines()
 pref=stock.split(marker,1)[0];assert len(re.findall(r'^ACTUAL_SQUARE_POLY_ORIGINAL_FULLCI ',pref,re.M))==19 and 'ACTUAL_SQUARE_POLY_EXACT_ORIGINAL_DEPENDENCIES 8 STD3' in pref and std(pref)==1
 if stage=='donor':
  assert r['actual_stage_kind']=='new_square_poly_arbitrary_scope_donor_only'
  x=raw_info(data,r['actual_donor']);assert [n for n in imports(x) if n!='Init']==[ANCHOR]
  logfile(data,'actual-square-poly-donor-ordinary-strict.log')
  checkedK(data,'actual-square-poly-donor-independent-K.log',DONOR)
  assert 'INDEPENDENT_SAVED_SQUARE_POLY_DONOR_EXACT_5_DECLS_SCOPE_OLD_D_UNIT_DEDICATED_PROOF_TYPES' in logfile(data,'actual-square-poly-donor-saved-raw-audit.log').splitlines()
 elif stage=='final':
  pp=prior['donor'];assert pp['actual_donor']==r['actual_donor'] and r['actual_stage_kind']=='new_native_root_square_poly_LLL_only'
  assert r['actual_module']==FINAL and r['actual_exact_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{FINAL}.after' and r['actual_changed_literal_path']=='LLL' and r['other_five_literal_identical'] is True and r['actual_stock_new_checked_declarations']==3
  assert all(r[x]is True for x in ('stock_doCheck_true','std3_only','actual_saved_root_type_scope_other_five_audit','actual_final_independent_K_exit0'))
  raw_info(data,{'module':FINAL,'raw_bytes':r['actual_raw_bytes'],'raw_sha256':r['actual_raw_sha256']},[PARENT,DONOR])
  assert 'ACTUAL_SQUARE_POLY_LLL_ONLY_5_LITERAL_IDENTICAL_THREE_STOCK_DOCHECK_TRUE' in stock.splitlines() and len(re.findall(r'^ACTUAL_SQUARE_POLY_LLL_STOCK_DOCHECK_TRUE ',stock,re.M))==3 and std(stock)==2
  assert 'INDEPENDENT_SAVED_NATIVE_SQUARE_POLY_LLL_ONLY_SAME_H3EXACT_OTHER_FIVE_LITERAL_IDENTICAL' in logfile(data,'actual-square-poly-final-saved-raw-audit.log').splitlines()
  checkedK(data,'actual-square-poly-final-independent-K.log',FINAL)
 else:raise AssertionError('unknown stage')
 return r
def validate():
 D=P(os.environ['RUNNER_TEMP'])/'h3-native-square-poly-accepted';idx=D/'RETURN-READY.json'
 if not idx.exists():return None
 q=json.loads(idx.read_text());assert q['schema']==SCHEMA and q['actual_parent_sha256']==PARENT_SHA and q['whole_inputs_closed']==4 and q['no_whole_input_increment'] is True
 stages=q['actual_stages'];assert 1<=len(stages)<=2 and [x['stage']for x in stages]==['donor','final'][:len(stages)] and sum(x['bytes']for x in stages)<=CAP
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
  print('ACTUAL_SQUARE_POLY_STAGE_PREVALIDATED',x['stage'],x['sha256'],x['bytes'],flush=True)
  del data
 return D,idx,q,rows

def selftest():
 assert len(SOURCE_PINS)==13 and SOURCE_PINS[DONOR+'.lean']==SRC_SHA
 assert PARENT_SHA=='0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89' and ANCHOR_SHA=='53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c'
 for r in ({},{'stage':'final','actual_accepted':True}):
  try:check_common(r,'donor')
  except (AssertionError,KeyError):continue
  raise AssertionError('synthetic invalid record accepted')
 print('SQUARE_POLY_SOURCE_ONLY_PUBLISHER_SCHEMA_TEST_OK_NO_ACTUAL_PROOF_OR_TOKEN',flush=True)
def main():
 if '--selftest'in sys.argv:selftest();return
 actual=validate()
 if '--collect'in sys.argv:
  with open(os.environ['GITHUB_OUTPUT'],'a')as f:
   if actual is None:f.write('ready=0\n');return
   # Artifact fallback includes only independently prevalidated indexed
   # exact files; an interrupted later archive/index cannot hide earlier.
   root,idx,q,stages=actual;subset=P(os.environ['RUNNER_TEMP'])/'h3-native-square-poly-indexed-accepted-artifact';subset.mkdir(exist_ok=False)
   for p0 in [idx]+[a for _,a,_,_ in stages]:
    target=subset/p0.name;os.link(p0,target);assert hf(target)==hf(p0)
   f.write('ready=1\naccepted_dir='+str(subset)+'\n')
  return
 if actual is None:raise RuntimeError('no actual accepted stage')
 if '--check-only'in sys.argv:return
 D,idx,q,stages=actual;run=os.environ['GITHUB_RUN_ID'];assert re.fullmatch('[0-9]+',run)
 identity=stages[-1][0]['sha256'];unique=ROOT+f'Actual-Native-Square-Poly-LLL-0bbad5ed-{run}-{identity}/'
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
    n=a.name+f'.part{len(parts):03d}';gs=put(n,b);parts.append({'name':n,'path':unique+n,'bytes':len(b),'sha256':hb(b),'git_blob':gs});print('ACTUAL_SQUARE_POLY_IMMUTABLE_BLOB',n,len(b),hb(b),gs,flush=True)
  assert 1<=len(parts)<=17 and sum(p['bytes']for p in parts)==x['bytes'];manifest.append({**x,'parts':parts,'member_sha256':ledger,'sha256sums_sha256':ls})
 docs={'MANIFEST.json':(json.dumps({'schema':q['schema'],'actual_parent_sha256':PARENT_SHA,'whole_inputs_closed':4,'no_whole_input_increment':True,'actual_verified_stages':manifest,'official_adoption_pending_root_dual_readback': True},indent=2)+'\n').encode(),'RETURN-READY.json':idx.read_bytes()}
 for n,b in docs.items():put(n,b)
 # Serial branch CAS; never force. If actual branch moved, preserve detached
 # commit & exact printed blobs for root's safe recovery, do not recalculate.
 assert api('GET','/git/ref/heads/'+BRANCH)['object']['sha']==head
 tree=api('GET','/git/commits/'+head)['tree']['sha'];tree=api('POST','/git/trees',{'base_tree':tree,'tree':entries})['sha'];rev=api('POST','/git/commits',{'message':'Preserve actual native square/poly LLL verified stages only','tree':tree,'parents':[head]})['sha']
 print('ACTUAL_SQUARE_POLY_DETACHED_COMMIT_BEFORE_NONFORCE',rev,head,tree,unique,flush=True);assert api('PATCH','/git/refs/heads/'+BRANCH,{'sha':rev,'force':False})['object']['sha']==rev
 print('ACTUAL_SQUARE_POLY_APPEND_COMMIT',rev,head,unique,flush=True)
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
  assert z==x['bytes'] and hh.hexdigest()==x['sha256'];print('ACTUAL_SQUARE_POLY_PUBLIC_STAGE_WHOLE_READBACK',x['stage'],z,x['sha256'],flush=True)
 for n,b in docs.items():
  with urllib.request.urlopen(RAW+rev+'/'+unique+n,timeout=120)as f:assert f.read(len(b)+1)==b
 print('ACTUAL_SQUARE_POLY_ALL_PUBLIC_VERIFIED_STAGES',rev,unique,len(manifest),flush=True)
if __name__=='__main__':main()
