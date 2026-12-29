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
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));count=j['actual_shared_accepted_groups'];assert 1<=count<=2 and j['actual_accepted_new_U4_selected_decl_count']==399*count and j['actual_canonical_inventory_total_unchanged']==16555 and j['actual_shared_plan_sha256']=='f87d139ea72e471914f505df72f10a90ad5edcdada97398c187ca9003f873054'
 assert j['FC_reuse_prohibited_until_exact_Base951_CI_guard'] and not j['actual_FC_base951_43_FullCI_checked'] and not j['whole_U4_closed'] and not j['official_root_changed'] and j['actual_prefix6_prior_raw_sha256']=='a22bd7481c884f60f26cfe816dbcdd389faaf56b5a41bf4b1a8d32de2740e0a0'
 arc=out/j['archive'];assert arc.is_file()and arc.stat().st_size==j['archive_bytes']and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  table=ledger(z,j['inner_member_count']);rd=lambda f:json.load(z.extractfile(f))
  pp='materialization/SOURCE-ONLY-EXACT-SHARED-FC979-U4-798-MOVE-ACCOUNTING-AND-DEPENDENCY-PLAN.json';q=rd(pp)
  assert table[pp]==j['actual_shared_plan_sha256'] and q['new_shared_move_count']==798 and q['original_future_selected_remaining_count']==12757 and q['exact_U4_native_boundary_count']==1620 and q['actual_already_accepted_prefix_count_within_closure']==44 and q['actual_FC_original_Base951_FullCI_guard_still_required']
  assert table['source/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz']=='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82' and table['source/H3-U4-Only-Actual-Prefix6-Shared798-Priority-Two399-Exact62SelectedOwner-SourceOnly-Dec29.tar.xz']=='cda9a4eb5d6f070f477762b4c812cad244c099108102a4463ea15b610024d6d9'
  orig=rd('prior/ACTUAL-ACCEPTED-SCC-006.json');oHash=table['prior/ACTUAL-ACCEPTED-SCC-006.json'];assert orig['actual_accepted'] and orig['actual_shard_index']==6 and orig['actual_raw_sha256']==j['actual_prefix6_prior_raw_sha256']==q['actual_prior_prefix6_raw_sha256'] and oHash==q['actual_prior_prefix6_receipt_sha256'] and orig['independent_K_exit0'] and orig['stock_kernel_doCheck_true_original_fullCI']
  pre=rd('logs/ACTUAL-PREFIX-RESTORE-RECEIPT.json');assert pre['actual_prefix_count']==6 and pre['actual_last_raw_sha256']==orig['actual_raw_sha256'] and pre['actual_last_receipt_sha256']==oHash and pre['no_old_kernel_replay'] and pre['actual_plan_sha256']==q['actual_original_plan_sha256']
  assert table['logs/ACTUAL-949-ORIGINAL-PROVIDER-IDENTITY-NO-EPHEMERAL-PATHS.tsv']==q['actual_original_provider_identity_sha256']=='43f914be6959f355054d86b78ce4bd19dbbfce15aad47a7f5a3cdaa91a568b4f'
  sub=rd('logs/ACTUAL-SHARED-62-RAW-PRIOR-PROVIDER-IDENTITY-SUBSET.json');assert sub['actual_subset_requested_owners']==62 and sub['actual_native_required_boundary_modules']==124 and sub['actual_standard_verified']==4873 and sub['actual_native_header_closure']==13727 and sub['all_subset_original_SHA_and_size_equal_prior_actual'] and sub['no_full_foreign_union_restore']
  guard=rd('logs/ACTUAL-U4-ONLY-SHARED-PRIORITY-FC-REUSE-PROHIBITED.json');assert guard['actual_U4_only_owned_selected_798'] and guard['FC_reuse_prohibited_until_exact_Base951_CI_guard'] and not guard['actual_FC_base951_43_FullCI_checked'] and guard['actual_shared_U4_plan_SHA256']==j['actual_shared_plan_sha256']
  assert table['logs/FC979-U4-SHARED-842-EXACT-ACTUAL-CLOSURE.tsv']=='f462bfdf5db095cc01b57da5d248511865e3830f17fd52b2affaea9687c941ed' and table['logs/FC979-U4-SHARED-1620-EXACT-ALREADY-NATIVE-BOUNDARY.tsv']=='29efd86352fe47940fac4e15d4d31e52b38d89992657f5ba266cdcb825b0016d'
  prev=orig;ph=oHash
  assert len(j['stages'])==count
  for i,a in enumerate(j['stages'],1):
   assert rd(f'groups/GROUP-{i:02}-READY.json')==a and a['actual_shared_group_index']==i and a['FC_reuse_prohibited_until_exact_Base951_CI_guard']
   b=z.extractfile('groups/'+a['archive']).read();assert H(b)==a['archive_sha256']and len(b)==a['archive_bytes']
   with tarfile.open(fileobj=io.BytesIO(b))as zz:
    tab=ledger(zz,9);rn=f'receipt/ACTUAL-U4-ONLY-SHARED-{i:02}.json';r=json.load(zz.extractfile(rn));assert r==a['actual_stage']and tab[rn]==a['actual_receipt_sha256']
    s=q['groups'][i-1];assert r['actual_accepted']and r['actual_shared_group_index']==i and r['actual_share_scope']=='U4_ONLY' and r['actual_module']==s['module'] and r['actual_selected_count']==399 and r['actual_selected_shard_sha256']==s['selected_sha256']==tab['actual-selected/'+s['selected']]
    assert r['actual_previous_accepted_module']==prev['actual_module'] and r['actual_previous_accepted_raw_sha256']==prev['actual_raw_sha256'] and r['actual_previous_accepted_receipt_sha256']==ph and r['actual_shared_materialization_plan_sha256']==j['actual_shared_plan_sha256']
    assert r['actual_original_inventory_sha256']==q['actual_original_inventory_sha256'] and r['actual_original_edges_sha256']==q['actual_original_edges_sha256'] and r['actual_original_SCC_plan_sha256']==q['actual_original_plan_sha256'] and r['actual_provider_subset_receipt_sha256']==table['logs/ACTUAL-SHARED-62-RAW-PRIOR-PROVIDER-IDENTITY-SUBSET.json'] and r['actual_U4_only_FC_prohibited_receipt_sha256']==table['logs/ACTUAL-U4-ONLY-SHARED-PRIORITY-FC-REUSE-PROHIBITED.json']
    assert all(r[k]is True for k in ['stock_kernel_doCheck_true_original_fullCI','independent_raw_exact_original_type_body_CI','standard_axioms_only','independent_K_exit0','prior_accepted_shards_load_only','FC_reuse_prohibited_until_exact_Base951_CI_guard'])and not r['actual_FC_base951_43_FullCI_checked']and not r['whole_U4_closed']and not r['official_root_changed']
    n=s['module'];assert tab['objects/'+n+'.olean']==r['actual_raw_sha256']and zz.getmember('objects/'+n+'.olean').size==r['actual_raw_bytes']
    st=checked_metrics(zz,f'shared{i:02}-stock');au=checked_metrics(zz,f'shared{i:02}-independent-raw-audit');kk=checked_metrics(zz,f'shared{i:02}-independent-K')
    assert f'ACTUAL_ONE_SHARD_STOCK_DOCKECK_TRUE_STD3_ALL_ORIGINAL_FULLCI_SAVED {n} 399'in st and 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY'in st and f'ACTUAL_INDEPENDENT_SHARD_RAW_EXACT_ORIGINAL_TYPE_BODY_CI {n} 399'in au and f'replaying {n}'in kk
    prev=r;ph=a['actual_receipt_sha256']
  assert prev['actual_raw_sha256']==j['actual_last_raw_sha256']
 print('ACTUAL_U4_ONLY_SHARED_PRIORITY_PARTIAL_PRECHECK_NO_FC_REUSE',count,j['archive_sha256'],j['archive_bytes'],flush=True)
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
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-Only-Shared798-Through%02d-Partial-'%(j['actual_shared_accepted_groups'],)+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual U4-only original shared-priority partial proof archive exact CI/K; FC reuse prohibited, official root unchanged','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_member_count'],'parts':parts,'actual_U4_shared_source_pack_sha':'cda9a4eb5d6f070f477762b4c812cad244c099108102a4463ea15b610024d6d9','actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False,'official_root_changed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve actual U4-only exact original shared-priority proof candidate; no FC reuse or official root change','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_ONLY_SHARED798_PARTIAL_REMOTE_CUSTODY_NO_FC_REUSE',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
