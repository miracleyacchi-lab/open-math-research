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
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));first=j['first_new_actual_original_shard'];last=j['last_new_actual_original_shard'];assert 7<=first<=last<=j['approved_last_original_shard']<=36 and (j['approved_last_original_shard']-first<7 or first==13 and j['approved_last_original_shard']==22) and j['actual_original_total_unchanged']==16555 and j['actual_shared_plan_sha256']=='f87d139ea72e471914f505df72f10a90ad5edcdada97398c187ca9003f873054'
 assert j['FC_reuse_prohibited_until_exact_Base951_CI_guard'] and not j['whole_U4_closed'] and not j['official_root_changed']
 arc=out/j['archive'];assert arc.is_file()and arc.stat().st_size==j['archive_bytes']and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  table=ledger(z,j['inner_member_count']);rd=lambda f:json.load(z.extractfile(f));rg=rd('plan/ADJUSTED-RANGE-SPEC.json');assert table['plan/ADJUSTED-RANGE-SPEC.json']==j['actual_range_spec_sha256']=='0ed552fd6963d6ff48f2568e0422f6d699e3fd1e53c1421e759b97b1535b6941' and rg['first_new']==first and rg['last_new']==j['approved_last_original_shard'] and rg['actual_prior_total_selected_count']==j['actual_prior_total_selected_count']
  sp='plan/SOURCE-ONLY-EXACT-SHARED-FC979-U4-798-MOVE-ACCOUNTING-AND-DEPENDENCY-PLAN.json';q=rd(sp);assert table[sp]==j['actual_shared_plan_sha256'] and rg['actual_shared_plan_sha256']==j['actual_shared_plan_sha256']
  assert table['source/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz']=='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82' and table['source/H3-U4-Actual-Shared798-Effective6465-Adjusted013-022-Exact4540-Selective393-RecoveredStock13AuditKThenOther9-SourceOnly-Dec29.tar.xz']=='ed349d6fb64537eb436c314da8a25f28828c0a78657b9c4efd39d2a1aafa804d'
  name='ACTUAL-U4-ONLY-SHARED-02.json'if first==7 else f'ACTUAL-ADJUSTED-SCC-{first-1:03}.json';p=rd('prior/'+name);ph=table['prior/'+name]
  assert p['actual_accepted']and p['independent_K_exit0']and p['FC_reuse_prohibited_until_exact_Base951_CI_guard']and p['actual_module']==rg['actual_prior_physical_tail_module']and p['actual_raw_sha256']==rg['actual_prior_physical_tail_raw_sha256']and ph==rg['actual_prior_physical_tail_receipt_sha256']
  pre=rd('logs/ACTUAL-U4-SHARED-EFFECTIVE-PREFIX-RESTORE-RECEIPT.json');assert pre['actual_original_contiguous_prefix']==first-1 and pre['actual_shared_accepted_groups']==2 and pre['actual_U4_selected_names_accepted']==rg['actual_prior_total_selected_count']and pre['actual_last_raw_sha256']==p['actual_raw_sha256']and pre['no_old_kernel_replay']
  assert table['logs/ACTUAL-949-ORIGINAL-PROVIDER-IDENTITY-NO-EPHEMERAL-PATHS.tsv']==rg['actual_original_provider_identity_sha256']=='43f914be6959f355054d86b78ce4bd19dbbfce15aad47a7f5a3cdaa91a568b4f'
  sub=rd('logs/ACTUAL-ADJUSTED-RANGE-RAW-PRIOR-PROVIDER-IDENTITY-SUBSET.json');assert sub['actual_adjusted_range_spec_sha256']==j['actual_range_spec_sha256']and sub['actual_subset_requested_owners']==rg['exact_source_owner_count']and sub['actual_native_required_boundary_modules']==124 and sub['actual_standard_verified']==4873 and sub['actual_native_header_closure']==13727 and sub['all_subset_original_SHA_and_size_equal_prior_actual']and sub['no_full_foreign_union_restore']
  assert len(j['stages'])==last-first+1;count=0
  for i,a in enumerate(j['stages'],first):
   assert rd(f'shards/SCC-{i:03}-READY.json')==a and a['actual_original_shard_index']==i and a['FC_reuse_prohibited_until_exact_Base951_CI_guard']
   b=z.extractfile('shards/'+a['archive']).read();assert H(b)==a['archive_sha256']and len(b)==a['archive_bytes']
   with tarfile.open(fileobj=io.BytesIO(b))as zz:
    tab=ledger(zz,10);rn=f'receipt/ACTUAL-ADJUSTED-SCC-{i:03}.json';r=json.load(zz.extractfile(rn));assert r==a['actual_stage']and tab[rn]==a['actual_receipt_sha256']
    s=rg['adjusted_groups'][i-first];num=s['remaining_count'];assert r['actual_accepted']and r['actual_original_shard_index']==i and r['actual_module']==s['module']and r['actual_selected_count']==num and r['actual_adjusted_original_selected_sha256']==s['remaining_selected_sha256']==tab[f'adjusted-selected/{i:03}.selected.tsv'] and r['actual_canonical_original_selected_sha256']==s['canonical_original_selected_sha256']==tab[f'canonical-selected/{i:03}.selected.tsv']
    assert r['actual_canonical_original_count']==s['canonical_original_count']and r['actual_moved_count_already_accepted_in_shared']==s['moved_to_shared_count']and num+r['actual_moved_count_already_accepted_in_shared']==r['actual_canonical_original_count']
    assert r['actual_previous_accepted_module']==p['actual_module']and r['actual_previous_accepted_raw_sha256']==p['actual_raw_sha256']and r['actual_previous_accepted_receipt_sha256']==ph and r['actual_range_spec_sha256']==j['actual_range_spec_sha256']and r['actual_shared_plan_sha256']==j['actual_shared_plan_sha256']
    assert all(r[k]is True for k in ['stock_kernel_doCheck_true_original_fullCI','independent_raw_exact_original_type_body_CI','standard_axioms_only','independent_K_exit0','prior_accepted_shards_load_only','FC_reuse_prohibited_until_exact_Base951_CI_guard'])and not r['whole_U4_closed']and not r['official_root_changed']
    n=s['module'];assert tab['objects/'+n+'.olean']==r['actual_raw_sha256']and zz.getmember('objects/'+n+'.olean').size==r['actual_raw_bytes']
    if i==13:
     rrn='logs/ACTUAL-STOCK013-RECOVERY-LOADED-ONLY-RECEIPT.json';rr=rd(rrn);assert r['actual_old_stock_reused_load_only_no_stock_replay'] and r['actual_original_stock_job']==162430837045 and table[rrn]==r['actual_stock_recovery_loaded_only_receipt_sha256'] and rr['actual_original_stock_job']==162430837045 and rr['actual_original_stock_mini_Git']=='c710966375f2f4303e99c9d484c71a3424247191' and rr['actual_original_stock_mini_sha256']=='a1d77cd8ddfe45eef393da4fe7b0a163d9b71d8b903ad5b4a74fe9a6b8c0362d' and rr['actual_prior_stock_reused_load_only'] and not rr['actual_accepted'] and rr['actual_stock_raw_sha256']==r['actual_raw_sha256']=='59fff93cd70c7c605b99532be6756409de28140472a55d648b631883379b068c' and rr['actual_original_stock_log_sha256']==tab['logs/adjusted013-stock.log'] and rr['actual_original_stock_metrics_sha256']==tab['logs/adjusted013-stock.log.metrics.json']
    gates=z.extractfile(f'logs/ACTUAL-FREE-MEM-GATES-SCC{i:03}.tsv').read().decode().splitlines();actual={}
    for line in gates:
     z0=re.fullmatch(r'ACTUAL_FREE_GATE_SCC[0-9]{3} ([A-Za-z-]+) attempt=([1-7]) available_kib=([0-9]+) required_kib=14500000',line);assert z0;phase,attempt,available=z0.groups();actual[phase]=int(available)
    assert set(actual)==({'before-independent-raw-audit','before-independent-K'} if i==13 else {'before-stock','before-independent-raw-audit','before-independent-K'}) and all(v>=14500000 for v in actual.values())
    st=checked_metrics(zz,f'adjusted{i:03}-stock');au=checked_metrics(zz,f'adjusted{i:03}-independent-raw-audit');kk=checked_metrics(zz,f'adjusted{i:03}-independent-K')
    assert f'ACTUAL_ONE_SHARD_STOCK_DOCKECK_TRUE_STD3_ALL_ORIGINAL_FULLCI_SAVED {n} {num}'in st and 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY'in st and f'ACTUAL_INDEPENDENT_SHARD_RAW_EXACT_ORIGINAL_TYPE_BODY_CI {n} {num}'in au and f'replaying {n}'in kk
    count+=num;p=r;ph=a['actual_receipt_sha256']
  assert count==j['actual_new_adjusted_decl_count']and p['actual_raw_sha256']==j['actual_last_raw_sha256']
 print('ACTUAL_U4_ADJUSTED_AFTER_SHARED_CONTIGUOUS_PARTIAL_PRECHECK_NO_FC_REUSE',first,last,count,j['archive_sha256'],flush=True)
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
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-Adjusted-After-Shared798-%03d-Through%03d-Partial-'%(j['first_new_actual_original_shard'],j['last_new_actual_original_shard'])+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual U4 adjusted original range partial proof after shared 798 exact CI/K; FC reuse prohibited, official root unchanged','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_member_count'],'parts':parts,'actual_U4_adjusted_source_pack_sha':'ed349d6fb64537eb436c314da8a25f28828c0a78657b9c4efd39d2a1aafa804d','actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False,'official_root_changed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve actual U4 adjusted original SCC range after shared798; no FC reuse or official root change','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 print('ACTUAL_DETACHED_VALIDATED_COMMIT_BEFORE_SINGLE_NONFORCE_CAS',co,head,nt,dest,H(mb),len(parts),flush=True)
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_ADJUSTED_AFTER_SHARED798_PARTIAL_REMOTE_CUSTODY_NO_FC_REUSE',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
