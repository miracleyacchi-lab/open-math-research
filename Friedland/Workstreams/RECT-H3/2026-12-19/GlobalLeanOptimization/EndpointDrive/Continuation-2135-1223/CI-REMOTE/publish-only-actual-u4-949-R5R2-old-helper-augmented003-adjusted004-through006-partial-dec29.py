#!/usr/bin/env python3
"""Separate publisher only. Never executes any archived proof and never changes official manifest.
Tokenless --check-only; bounded serial transfer; fast-forward only; immutable whole/member readback."""
import sys,os,json,hashlib,tarfile,re,pathlib,urllib.request,urllib.parse,urllib.error,time,base64,io
P=pathlib.Path;repo='miracleyacchi-lab/open-math-research';branch='research/rect-h3-global-lean-plan-20261219';base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
PARENT='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898';SRC='9d66c5cf88b31168039261d269bc6a68576a3c9bae3e93cb3c041213ec628fce';DONOR='e5fb5529274b473747943ab6fb58f74097eaff197a1d6ec98c0f7bc5721b6947';CHAIN='7ce3e28166f3718195cf3586e10c5a0006b56097fb8c412a19242f3413585685';PRIOR_SPEC='785fef8131645535a67523edc93d652be5f252f6c324157ff750001f3b84f8da';PRIOR_RECEIPT='103a222d562e5dd218897de29d0272f843815292385af45133cedd619c86a23c'
def H(b):return hashlib.sha256(b).hexdigest()
def hf(p):
 with p.open('rb')as f:return hashlib.file_digest(f,'sha256').hexdigest()
def gid(b):return hashlib.sha1(f'blob {len(b)}\0'.encode()+b).hexdigest()
def get(url,method='GET',obj=None,token=None,retries=3):
 headers={'User-Agent':'H3-u4-actual-original-root-candidate-publisher','Accept':'application/vnd.github+json'}
 if token:headers['Authorization']='Bearer '+token
 data=None if obj is None else json.dumps(obj,separators=(',',':')).encode()
 if data:headers['Content-Type']='application/json'
 for i in range(retries):
  try:
   with urllib.request.urlopen(urllib.request.Request(url,data=data,method=method,headers=headers),timeout=90)as f:return f.read()
  except urllib.error.HTTPError as e:
   if e.code not in (429,500,502,503,504)or i+1==retries:raise
  except (TimeoutError,urllib.error.URLError):
   if i+1==retries:raise
  time.sleep(2**i+1)
def api(rel,method='GET',obj=None,token=None,retries=3):return json.loads(get('https://api.github.com/repos/'+repo+'/'+rel,method,obj,token,retries))
def pubraw(commit,path):return get('https://raw.githubusercontent.com/'+repo+'/'+commit+'/'+path)

def ledger(z,count):
 b=z.extractfile('SHA256SUMS').read();tab={f:h for h,f in[l.split('  ',1)for l in b.decode().splitlines()]};assert len(tab)==count and set(z.getnames())==set(tab)|{'SHA256SUMS'}
 for f,h in tab.items():
  p=P(f);assert not p.is_absolute() and '..'not in p.parts and z.getmember(f).isfile() and hashlib.file_digest(z.extractfile(f),'sha256').hexdigest()==h,f
 return tab
def checked_metrics(z,name):
 x=json.load(z.extractfile('logs/'+name+'.log.metrics.json'));assert x['actual_exit']==0 and x['reason']is None and x['peak_rss_bytes']<=x['reviewed_limit_bytes']
 return z.extractfile('logs/'+name+'.log').read().decode()
def check_stage(out):
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));assert j['first_new_actual_shard']==4 and 3<=j['last_new_actual_shard']<=6 and j['approved_last_shard']==6 and j['actual_current_native_parent_sha256']==PARENT and not j['whole_U4_closed'] and not j['official_root_changed'] and j['root_review_and_remote_readback_fresh_restore_required']
 assert j['actual_new_augmentation_rec_count']==1 and j['actual_materialization_patch_sha256']=='1e619fc8affc7b3f302d76fbf224e90a368ba07218be1fdff2d40b02934ad233'
 arc=out/j['archive'];assert arc.is_file() and arc.stat().st_size==j['archive_bytes'] and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  table=ledger(z,j['inner_member_count']);rd=lambda f:json.load(z.extractfile(f))
  plan=rd('actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json');assert plan['actual_selected_count']==16555 and len(plan['shards'])==36 and table['actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json']==j['actual_plan_sha256']=='0b3f50a91076a5e22a3724ff3172ee01fe7ef4f31faeea5800f25bc1a7e0177d'
  assert table['source/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz']=='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82'
  assert table['source/H3-U4-949-R5R2-Exact-Old-Helper-Included-Actual-Missing-Generated-Rec-Independent-K-Immutable-Augment003-And-Adjusted004-Through006-SourceOnly-Dec29.tar.xz']=='fd31076279ffe6f1e6deec7e64a962d17689efa650d8825fd0719e4210e029ba'
  prep=rd('logs/ACTUAL-PREFIX-RESTORE-RECEIPT.json');assert prep['actual_prefix_count']==3 and prep['actual_last_raw_sha256']=='21712f0e0d83a78d524ef4dc4289e4705bce930556074f9dfc9ee376d092b617' and prep['actual_archive_sha_list']==['d1b12feb6324dd95d81d7e8116023e95c56089202d732bef041e053ca84ad606','e008054ff77191d3e46ca7084b980d14b82dfb41aff80eefb7160932ec8a845b'] and prep['no_old_kernel_replay'] and not prep['whole_U4_closed']
  assert table['logs/ACTUAL-949-ORIGINAL-PROVIDER-IDENTITY-NO-EPHEMERAL-PATHS.tsv']==prep['actual_original_provider_identity_sha256']=='43f914be6959f355054d86b78ce4bd19dbbfce15aad47a7f5a3cdaa91a568b4f'
  assert table['logs/EXACT-APPROVED-FINAL-DONOR-REVIEW.json']==DONOR and table['logs/EXACT-APPROVED-CHAIN-REVIEW.json']==CHAIN and table['logs/APPROVED-LATEST-PRIOR-SPEC.json']==PRIOR_SPEC and table['logs/APPROVED-LATEST-PRIOR-RECEIPT.json']==PRIOR_RECEIPT
  aug=rd('augmentation/ACTUAL-AUGMENTED-003-PACK-READY.json');assert aug==j['actual_augmented_prior'] and aug['actual_augmentation_only'] and not aug['official_root_changed'] and not aug['whole_U4_closed']
  b=z.extractfile('augmentation/'+aug['archive']).read();assert len(b)==aug['archive_bytes'] and H(b)==aug['archive_sha256']
  with tarfile.open(fileobj=io.BytesIO(b))as zz:
   tab=ledger(zz,15);r=json.load(zz.extractfile('receipt/ACTUAL-AUGMENTED-SCC-003.json'));assert r==aug['actual_stage'] and tab['receipt/ACTUAL-AUGMENTED-SCC-003.json']==aug['actual_receipt_sha256']
   old=json.load(zz.extractfile('prior/ACTUAL-ACCEPTED-SCC-003.json'));assert old['actual_accepted'] and old['stock_kernel_doCheck_true_original_fullCI'] and old['independent_K_exit0'] and old['actual_shard_index']==3 and old['actual_selected_count']==500 and old['actual_raw_sha256']==prep['actual_last_raw_sha256'] and tab['prior/ACTUAL-ACCEPTED-SCC-003.json']==prep['actual_last_receipt_sha256']==r['actual_original_unaugmented_shard003_receipt_sha256']
   assert r['actual_accepted'] and r['actual_shard_index']==3 and r['actual_selected_count']==501 and r['actual_new_missing_rec_additions']==1 and r['actual_original_unaugmented_shard003_raw_sha256']==old['actual_raw_sha256'] and r['actual_unchanged_prior_500_fullCI'] and r['actual_metadata_only_augmentation_no_stock_proof_replay'] and not r['stock_kernel_doCheck_true_original_fullCI']
   assert all(r[k]is True for k in ['actual_independent_K_of_new_501_object_exit0','actual_imported_original_form_mk_rec_exact_CI','actual_retained_old500_prior_stock_and_K_exact','actual_added_rec_mini_doCheck_and_K_exact','independent_K_exit0','independent_raw_exact_original_type_body_CI','standard_axioms_only','prior_accepted_shards_load_only'])
   assert r['actual_current_native_parent_sha256']==PARENT and r['actual_SCC_plan_sha256']==j['actual_plan_sha256'] and not r['whole_U4_closed'] and not r['official_root_changed']
   n=r['actual_module'];assert n=='NativeFourth949ExactOriginalSCCShard003PlusMissingRecursorDec29' and tab['objects/'+n+'.olean']==r['actual_raw_sha256'] and zz.getmember('objects/'+n+'.olean').size==r['actual_raw_bytes']
   patch=json.load(zz.extractfile('materialization/EXACT-MATERIALIZATION-PATCH-003-004-REC-MOVE.json'));assert tab['materialization/EXACT-MATERIALIZATION-PATCH-003-004-REC-MOVE.json']==j['actual_materialization_patch_sha256']==r['actual_materialization_patch_sha256'] and patch['actual_augmented_selected_count']==501 and patch['actual_new_shard004_adjusted_count']==499 and patch['total_original_selected_names_unchanged']==16555 and patch['all_other_shards_unchanged'] and patch['actual_moved_original_CI_name']=='Pay442.Form.rec'
   assert patch['actual_prior_shard003_original_selected_sha256']==plan['shards'][2]['selected_sha256'] and patch['actual_old_shard004_original_selected_sha256']==plan['shards'][3]['selected_sha256'] and patch['actual_augmented_selected_sha256']==tab['materialization/003.augmented.selected.tsv']==r['actual_selected_shard_sha256'] and patch['actual_new_shard004_adjusted_selected_sha256']==tab['materialization/004.adjusted.selected.tsv']
   mini=zz.extractfile('original-mini/H3-U4-949-Actual-Missing-Pay442-Form-Rec-Exact-Original-Minimal-Init-Kernel-Independent-K-Dec29.tar.xz').read();assert len(mini)==116264 and H(mini)=='ddac42f2e71fdbde54fb4b3ee741242bd6dcd9f57ade4eb190b6337d837209fe'
   with tarfile.open(fileobj=io.BytesIO(mini))as m:
    mt=ledger(m,16);assert H(m.extractfile('SHA256SUMS').read())=='a5316158eba4dc67f0b7521bb8c7c97dc3b34043c2482e506563d6484a0221a5'
    rec=json.load(m.extractfile('ACTUAL-MINIMAL-ORIGINAL-PAY442-REC-KERNEL-INDEPENDENT-K-ACCEPTED.json'));assert rec['actual_original_CI_exact_and_doCheck_true'] and rec['actual_independent_K_exit0'] and rec['no_axioms'] and rec['actual_accepted_prior_shard003_raw_sha256']==old['actual_raw_sha256'] and rec['actual_mini_raw_sha256']==mt['ActualPay442OriginalFormRecursorMinimalInitDec29.olean']==r['actual_mini_independent_K_rec_sha256']=='c05ac2b0e4a27ea26e6f4b204ed19026ea6e667b655ab65db37ba2150c9037dd'
   assert 'ACTUAL_METADATA_ONLY_AUGMENT_OLD500_EXACT_NEW_RECURSOR_1_NO_STOCK_REPLAY_AWAITS_NEW_OBJECT_INDEPENDENT_K'in checked_metrics(zz,'augment003-metadata-save')
   assert 'ACTUAL_INDEPENDENT_AUGMENTED_501_RAW_FULL_CI_OLD500_UNCHANGED_EXACT_ONE_GENERATED_RECURSOR'in checked_metrics(zz,'augment003-independent-raw-audit')
   assert 'replaying '+n in checked_metrics(zz,'augment003-independent-K')
   assert 'ACTUAL_NATIVE_AUGMENTED_MODULE_IMPORTED_FORM_MK_REC_EXACT_ORIGINAL_FULLCI_LOAD_ONLY'in checked_metrics(zz,'augment003-actual-native-import-CI-audit')
  prev=r;prevReceipt=aug['actual_receipt_sha256'];sc=1
  assert len(j['stages'])==j['actual_accepted_following_shard_count']==j['last_new_actual_shard']-3
  for n,a in enumerate(j['stages'],4):
   assert rd(f'shards/SCC-{n:03}-READY.json')==a and a['actual_shard_index']==n
   b=z.extractfile('shards/'+a['archive']).read();assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256']
   with tarfile.open(fileobj=io.BytesIO(b))as zz:
    tab=ledger(zz,13 if n==4 else 9);r=json.load(zz.extractfile(f'receipt/ACTUAL-ACCEPTED-SCC-{n:03}.json'));assert r==a['actual_stage'] and tab[f'receipt/ACTUAL-ACCEPTED-SCC-{n:03}.json']==a['actual_receipt_sha256']
    s=plan['shards'][n-1];num=499 if n==4 else s['count'];assert r['actual_accepted'] and r['actual_shard_index']==n and r['actual_module']==s['module'] and r['actual_selected_count']==num
    if n==4:
     assert r['actual_original_plan_shard_count']==500 and r['actual_moved_original_rec_count']==1 and r['actual_original_shard_selected_sha256']==s['selected_sha256']==tab['actual-selected/'+s['selected']]
     assert r['actual_selected_shard_sha256']==patch['actual_new_shard004_adjusted_selected_sha256']==tab['materialization/004.adjusted.selected.tsv'] and tab['materialization/EXACT-MATERIALIZATION-PATCH-003-004-REC-MOVE.json']==j['actual_materialization_patch_sha256'] and tab['prior/ACTUAL-AUGMENTED-SCC-003.json']==prevReceipt
     oldset=zz.extractfile('actual-selected/'+s['selected']).read().decode().splitlines();adj=zz.extractfile('materialization/004.adjusted.selected.tsv').read().decode().splitlines();assert len(oldset)==500 and oldset.count('Base442\tPay442.Form.rec')==1 and adj==[x for x in oldset if x!='Base442\tPay442.Form.rec']
    else:assert r['actual_selected_shard_sha256']==s['selected_sha256']==tab['actual-selected/'+s['selected']]
    assert r['actual_previous_accepted_module']==prev['actual_module'] and r['actual_previous_accepted_raw_sha256']==prev['actual_raw_sha256'] and r['actual_previous_accepted_receipt_sha256']==prevReceipt and r['actual_SCC_plan_sha256']==j['actual_plan_sha256']
    for k in ['stock_kernel_doCheck_true_original_fullCI','independent_raw_exact_original_type_body_CI','standard_axioms_only','independent_K_exit0','prior_accepted_shards_load_only']:assert r[k]is True
    assert not r['whole_U4_closed'] and not r['official_root_changed'] and tab['objects/'+s['module']+'.olean']==r['actual_raw_sha256'] and zz.getmember('objects/'+s['module']+'.olean').size==r['actual_raw_bytes']
    st=checked_metrics(zz,f'shard{n:03}-stock');au=checked_metrics(zz,f'shard{n:03}-independent-raw-audit');kk=checked_metrics(zz,f'shard{n:03}-independent-K')
    assert f'ACTUAL_ONE_SHARD_STOCK_DOCKECK_TRUE_STD3_ALL_ORIGINAL_FULLCI_SAVED {s["module"]} {num}'in st and 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY'in st and f'ACTUAL_INDEPENDENT_SHARD_RAW_EXACT_ORIGINAL_TYPE_BODY_CI {s["module"]} {num}'in au and f'replaying {s["module"]}'in kk
    prev=r;prevReceipt=a['actual_receipt_sha256'];sc+=r['actual_selected_count']
  assert prev['actual_raw_sha256']==j['last_actual_raw_sha256'] and sc==j['actual_new_selected_decl_count']
 print('ACTUAL_R5_AUGMENTED_AND_FOLLOWING_RANGE_PARTIAL_PRECHECK',j['last_new_actual_shard'],j['archive_sha256'],j['archive_bytes'],flush=True)
 return j,j,arc,ready
def current_parent(head):
 # Partial proof custody remains valid even when unrelated native leaves advance.
 m=json.loads(pubraw(head,base+'/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'));assert int(m['revision'])>=685
 return m['revision']
def publish(out,token):
 j,rec,arc,ready=check_stage(out)
 ref='git/ref/heads/'+urllib.parse.quote(branch,safe='')
 head=api(ref,token=token)['object']['sha'];rev=current_parent(head);tree0=api('git/commits/'+head,token=token)['tree']['sha']
 run=os.environ['GITHUB_RUN_ID'];assert run.isdigit()
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-949-R5-Augmented003-Through%03d-Partial-'%(j['last_new_actual_shard'],)+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual original augmented 003 and contiguous following SCC partial proof archive; actual independently K checked exact CI; official root unchanged','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_member_count'],'parts':parts,'actual_R5_source_pack_sha':'fd31076279ffe6f1e6deec7e64a962d17689efa650d8825fd0719e4210e029ba','actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False,'official_root_changed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve actual U4 exact immutable augmented SCC003 and following partial accepted range; no official root change','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_949_R5_AUGMENTED_PARTIAL_REMOTE_CUSTODY_ONLY',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
