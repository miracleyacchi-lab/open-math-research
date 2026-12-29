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

def check_stage(out):
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));n=j['actual_module'];assert n=='NativeFourth949ExactOriginalSCCShard001Dec29'
 assert j['official_previous_exact_parent_sha']==PARENT and j['whole_U4_closed'] is False and j['official_root_changed'] is False and j['root_review_and_remote_readback_fresh_restore_required'] is True
 arc=out/j['return_archive'];assert arc.name=='H3-U4-949-Actual-R3-First-Original-Selected-SCC-Partial-Dec29.tar.xz' and arc.is_file() and arc.stat().st_size==j['archive_bytes'] and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  b=z.extractfile('SHA256SUMS').read();table={f:h for h,f in[l.split('  ',1)for l in b.decode().splitlines()]};assert len(table)==j['inner_sha_count'] and set(z.getnames())==set(table)|{'SHA256SUMS'}
  for f,h in sorted(table.items()):
   p=P(f);assert not p.is_absolute() and '..'not in p.parts and z.getmember(f).isfile();assert hashlib.file_digest(z.extractfile(f),'sha256').hexdigest()==h,('member SHA',f)
  rd=lambda f:json.load(z.extractfile(f))
  txt=lambda f:z.extractfile(f).read().decode()
  r=rd('logs/ACTUAL-FIRST-SCC-ACCEPTED-RECEIPT.json')
  assert r['actual_accepted'] is True and r['actual_shard_index']==1 and r['actual_module']==n and r['actual_current_native_parent_sha256']==PARENT and r['whole_U4_closed']is False and r['official_root_changed']is False
  for k in ['stock_kernel_doCheck_true_original_fullCI','independent_raw_exact_original_type_body_CI','standard_axioms_only','independent_K_exit0','prior_R2_actual_witnesses_not_replayed','root_review_dual_custody_required']:assert r[k]is True
  assert table['objects/'+n+'.olean']==r['actual_raw_sha256']==j['actual_raw_sha256'] and z.getmember('objects/'+n+'.olean').size==r['actual_raw_bytes']==j['actual_raw_bytes']
  for k,h in [('source/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz','fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82'),('logs/EXACT-APPROVED-FINAL-DONOR-REVIEW.json',DONOR),('logs/EXACT-APPROVED-CHAIN-REVIEW.json',CHAIN),('logs/APPROVED-LATEST-PRIOR-SPEC.json',PRIOR_SPEC),('logs/APPROVED-LATEST-PRIOR-RECEIPT.json',PRIOR_RECEIPT)]:assert table[k]==h
  old=rd('logs/ACTUAL-R2-ORIGINAL-WITNESS-AND-MEMORY-EVIDENCE-PIN.json');assert old['original_diagnostic_sha256']=='b88d9d65294ba8d5a2d963711c92f11666f067f50b8cc2e699afbe4c1fe0efad' and old['prior_K_pass'] and old['three_native_thm_doCheck_true_std3_witness_log_preserved'] and old['temporary_witness_raw_not_saved']
  inv=txt('logs/fullCI-inventory-only.log');assert 'ACTUAL_INVENTORY_ONLY_ALL_REACHED_FULL_CI_NO_PROOF_REPLAY'in inv
  plan=rd('actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json');assert plan['status']=='ACTUAL_LEAN_FULLCI_INVENTORY_PLAN_NO_SHARD_PROOF_YET' and table['actual-SCC-plan/EXACT-SCC-SHARD-PLAN.json']==r['actual_SCC_plan_sha256']
  assert table['actual-inventory/inventory.selected.tsv']==plan['selected_sha256']==r['actual_inventory_sha256'] and table['actual-inventory/inventory.actual_edges.tsv']==plan['actual_edges_sha256']==r['actual_dependency_map_sha256']
  assert table['logs/ACTUAL-949-ORIGINAL-PROVIDER-IDENTITY-NO-EPHEMERAL-PATHS.tsv']==r['actual_provider_identity_sha256']
  original=set(txt('actual-inventory/inventory.selected.tsv').splitlines());seen=set();score='RectangularH3.Upper.Ridge.Fine.score808._proof_1';donor='RectangularH3.Upper.Ridge.fourth949'
  for sh in plan['shards']:
   f='actual-SCC-plan/'+sh['selected'];rows=txt(f).splitlines();assert table[f]==sh['selected_sha256'] and len(rows)==sh['count'] and 0<len(rows)<=500 and not (seen&set(rows));seen.update(rows)
   if sh['isolates_actual_score808_excess_mem']:assert any(x.split('\t')[-1]==score for x in rows)
   if sh['has_terminal_donor']:assert sh==plan['shards'][-1] and any(x.split('\t')[-1]==donor for x in rows)
  assert seen==original and len(original)==plan['actual_selected_count'] and len(plan['shards'])==r['actual_shard_count_total']
  first=plan['shards'][0];assert first['module']==n and first['count']==r['actual_selected_count'] and first['selected_sha256']==r['actual_selected_shard_sha256']
  for fn in ['fullCI-inventory-only','shard001-stock','shard001-independent-raw-audit','shard001-independent-K']:
   m=rd('logs/'+fn+'.log.metrics.json');assert m['actual_exit']==0 and m['reason']is None and m['peak_rss_bytes']<=m['reviewed_limit_bytes']
  st=txt('logs/shard001-stock.log');au=txt('logs/shard001-independent-raw-audit.log');k=txt('logs/shard001-independent-K.log')
  assert f'ACTUAL_ONE_SHARD_STOCK_DOCKECK_TRUE_STD3_ALL_ORIGINAL_FULLCI_SAVED {n} {first["count"]}'in st and 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY'in st and f'ACTUAL_INDEPENDENT_SHARD_RAW_EXACT_ORIGINAL_TYPE_BODY_CI {n} {first["count"]}'in au and f'replaying {n}'in k
  assert not any(f.startswith('objects/') and f!='objects/'+n+'.olean' for f in table)
 print('ACTUAL_949_FIRST_SCC_PARTIAL_PRECHECK',n,j['actual_raw_sha256'],j['archive_bytes'],j['inner_sha_count'],flush=True)
 return j,r,arc,ready
def current_parent(head):
 m=json.loads(pubraw(head,base+'/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'));ks=[k for k,v in m.items()if k.startswith('current_counts_')and isinstance(v,dict)and 'raw'in v];r=m[max(ks)]
 assert int(m['revision'])>=669 and r['raw']==PARENT and r['whole_inputs_closed']==4 and 'U4'in r['remaining'],('official parent changed; artifact retained; no publish',r.get('raw'))
 return m['revision']
def publish(out,token):
 j,rec,arc,ready=check_stage(out)
 ref='git/ref/heads/'+urllib.parse.quote(branch,safe='')
 head=api(ref,token=token)['object']['sha'];rev=current_parent(head);tree0=api('git/commits/'+head,token=token)['tree']['sha']
 run=os.environ['GITHUB_RUN_ID'];assert run.isdigit()
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-949-R3-Original-First-SCC-Partial-'+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual native first exact original proof shard with actual fullCI inventory, stock original CI/std3 and independent K. Partial custody only; official root unchanged.','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_sha_count'],'parts':parts,'actual_R3_source_pack_sha':'fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82','actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False,'official_root_changed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve actual U4 exact original first SCC proof and complete inventory; no official root change','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_949_FIRST_SCC_PARTIAL_REMOTE_CUSTODY_ONLY',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
