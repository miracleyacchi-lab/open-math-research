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
def check_stage(out):
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));assert j['first_new_actual_shard']==2 and 2<=j['last_new_actual_shard']<=6 and j['approved_last_shard']==6 and j['actual_current_native_parent_sha256']==PARENT and not j['whole_U4_closed']and not j['official_root_changed']and j['root_review_and_remote_readback_fresh_restore_required']
 arc=out/j['archive'];assert arc.is_file() and arc.stat().st_size==j['archive_bytes'] and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  table=ledger(z,j['inner_member_count']);rd=lambda f:json.load(z.extractfile(f))
  plan=rd('actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json');assert plan['actual_selected_count']==16555 and len(plan['shards'])==36 and table['actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json']==j['actual_plan_sha256']=='0b3f50a91076a5e22a3724ff3172ee01fe7ef4f31faeea5800f25bc1a7e0177d'
  prior=rd('prior/ACTUAL-ACCEPTED-SCC-001.json');assert prior['actual_accepted'] and prior['actual_shard_index']==1 and prior['actual_raw_sha256']=='6ab313af0c9045f916a680db0cfad18cf1eae77ab448d011b6362638bb7f2ca9' and prior['independent_K_exit0'] and prior['stock_kernel_doCheck_true_original_fullCI'] and not prior['official_root_changed']
  assert table['prior/ACTUAL-ACCEPTED-SCC-001.json']==j['prior_accepted_prefix_receipt_sha256']
  assert table['source/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz']=='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82'
  assert table['source/H3-U4-949-R4-Actual-First-SCC-Restore-LoadOnly-Range-002-006-Source-Dec29.tar.xz']=='9478f59f6d059c7cb8190ff78df5e5f5dce55e5c1e05cd3774e30799878707a4'
  prep=rd('logs/ACTUAL-PREFIX-RESTORE-RECEIPT.json');assert prep['actual_prefix_count']==1 and prep['actual_last_raw_sha256']==prior['actual_raw_sha256'] and prep['actual_archive_sha256']=='d1b12feb6324dd95d81d7e8116023e95c56089202d732bef041e053ca84ad606' and prep['no_old_kernel_replay'] and not prep['whole_U4_closed']
  assert table['logs/ACTUAL-949-ORIGINAL-PROVIDER-IDENTITY-NO-EPHEMERAL-PATHS.tsv']==prior['actual_provider_identity_sha256']=='43f914be6959f355054d86b78ce4bd19dbbfce15aad47a7f5a3cdaa91a568b4f'
  assert table['logs/EXACT-APPROVED-FINAL-DONOR-REVIEW.json']==DONOR and table['logs/EXACT-APPROVED-CHAIN-REVIEW.json']==CHAIN and table['logs/APPROVED-LATEST-PRIOR-SPEC.json']==PRIOR_SPEC and table['logs/APPROVED-LATEST-PRIOR-RECEIPT.json']==PRIOR_RECEIPT
  prev=prior;prevReceipt=j['prior_accepted_prefix_receipt_sha256'];sc=0
  assert len(j['stages'])==j['actual_accepted_shard_count']==j['last_new_actual_shard']-1
  for n,a in enumerate(j['stages'],2):
   assert rd(f'shards/SCC-{n:03}-READY.json')==a and a['actual_shard_index']==n
   b=z.extractfile('shards/'+a['archive']).read();assert len(b)==a['archive_bytes'] and H(b)==a['archive_sha256']
   with tarfile.open(fileobj=io.BytesIO(b))as zz:
    tab=ledger(zz,a['inner_member_count']);r=json.load(zz.extractfile(f'receipt/ACTUAL-ACCEPTED-SCC-{n:03}.json'));assert r==a['actual_stage'] and tab[f'receipt/ACTUAL-ACCEPTED-SCC-{n:03}.json']==a['actual_receipt_sha256']
    s=plan['shards'][n-1];assert r['actual_accepted'] and r['actual_shard_index']==n and r['actual_module']==s['module'] and r['actual_selected_count']==s['count'] and r['actual_selected_shard_sha256']==s['selected_sha256']==tab['actual-selected/'+s['selected']]
    assert r['actual_previous_accepted_module']==prev['actual_module'] and r['actual_previous_accepted_raw_sha256']==prev['actual_raw_sha256'] and r['actual_previous_accepted_receipt_sha256']==prevReceipt and r['actual_SCC_plan_sha256']==j['actual_plan_sha256']
    for k in ['stock_kernel_doCheck_true_original_fullCI','independent_raw_exact_original_type_body_CI','standard_axioms_only','independent_K_exit0','prior_accepted_shards_load_only']:assert r[k]is True
    assert not r['whole_U4_closed']and not r['official_root_changed']and tab['objects/'+s['module']+'.olean']==r['actual_raw_sha256'] and zz.getmember('objects/'+s['module']+'.olean').size==r['actual_raw_bytes']
    for k in ['stock','independent-raw-audit','independent-K']:
     x=json.load(zz.extractfile(f'logs/shard{n:03}-{k}.log.metrics.json'));assert x['actual_exit']==0 and x['reason']is None
    st=zz.extractfile(f'logs/shard{n:03}-stock.log').read().decode();au=zz.extractfile(f'logs/shard{n:03}-independent-raw-audit.log').read().decode();kk=zz.extractfile(f'logs/shard{n:03}-independent-K.log').read().decode()
    assert f'ACTUAL_ONE_SHARD_STOCK_DOCKECK_TRUE_STD3_ALL_ORIGINAL_FULLCI_SAVED {s["module"]} {s["count"]}'in st and 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY'in st and f'ACTUAL_INDEPENDENT_SHARD_RAW_EXACT_ORIGINAL_TYPE_BODY_CI {s["module"]} {s["count"]}'in au and f'replaying {s["module"]}'in kk
    prev=r;prevReceipt=a['actual_receipt_sha256'];sc+=r['actual_selected_count']
  assert prev['actual_raw_sha256']==j['last_actual_raw_sha256'] and sc==j['actual_accepted_decls']
 print('ACTUAL_R4_RANGE_PARTIAL_PRECHECK',j['first_new_actual_shard'],j['last_new_actual_shard'],j['archive_sha256'],j['archive_bytes'],flush=True)
 return j,j,arc,ready
def current_parent(head):
 # Partial proof custody remains valid even when unrelated native leaves advance.
 m=json.loads(pubraw(head,base+'/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'));assert int(m['revision'])>=682
 return m['revision']
def publish(out,token):
 j,rec,arc,ready=check_stage(out)
 ref='git/ref/heads/'+urllib.parse.quote(branch,safe='')
 head=api(ref,token=token)['object']['sha'];rev=current_parent(head);tree0=api('git/commits/'+head,token=token)['tree']['sha']
 run=os.environ['GITHUB_RUN_ID'];assert run.isdigit()
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-949-R4-SCC-%03d-%03d-Partial-'%(j['first_new_actual_shard'],j['last_new_actual_shard'])+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual original native SCC contiguous partial proof archive; all newly selected exact CI/standard3/K; official root unchanged','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_member_count'],'parts':parts,'actual_R4_source_pack_sha':'9478f59f6d059c7cb8190ff78df5e5f5dce55e5c1e05cd3774e30799878707a4','actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False,'official_root_changed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve actual U4 exact original SCC 002–006 contiguous accepted partial proof range; no official root change','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_949_R4_RANGE_PARTIAL_REMOTE_CUSTODY_ONLY',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
