#!/usr/bin/env python3
"""Separate publisher only. Never executes any archived proof and never changes official manifest.
Tokenless --check-only; bounded serial transfer; fast-forward only; immutable whole/member readback."""
import sys,os,json,hashlib,tarfile,re,pathlib,urllib.request,urllib.parse,urllib.error,time,base64,io
P=pathlib.Path;repo='miracleyacchi-lab/open-math-research';branch='research/rect-h3-global-lean-plan-20261219';base='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
PARENT='0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89';SRC='345daa5652b31df73f1c8cbf6d93c4aad9c241ebdc4bb84f3243c2f65dd8f089';DONOR='d8b9742a676d63f2fd5598fb030123040a6769b2af331169cb70255c9ef1e406';CHAIN='0753f7e0a04542b1b5b339b47634aa678afc248453ba4c2e29d3cab98a1147fe';PRIOR_SPEC='84690944b35579de744c7272e22785804e336d552588ebb206b25a93483e482f';PRIOR_RECEIPT='0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a'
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
 r=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(r));n=j['actual_module'];assert n=='NativeFiveAfterExactOriginalFourthDonor838DirectOnVerifiedLatestCurrentDec29'
 assert j['official_previous_exact_parent_sha']==PARENT and j['whole_U4_closed'] is False and j['root_review_and_remote_readback_fresh_restore_required'] is True
 arc=out/j['return_archive'];assert arc.name==n+'.tar.xz' and arc.is_file()and arc.stat().st_size==j['archive_bytes']and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  s=z.extractfile('SHA256SUMS').read();table={f:h for h,f in [l.split('  ',1)for l in s.decode().splitlines()]}
  assert len(table)==j['inner_sha_count'] and set(z.getnames())==set(table)|{'SHA256SUMS'}
  for f,h in sorted(table.items()):
   p=P(f);assert not p.is_absolute()and '..'not in p.parts and z.getmember(f).isfile()
   assert hashlib.file_digest(z.extractfile(f),'sha256').hexdigest()==h,('member hash mismatch',f)
  rec=json.load(z.extractfile('logs/ACTUAL-READY-FOR-ROOT-REVIEW-NOT-YET-REMOTE.json'))
  for k in ['actual_accepted','stock_doCheck_true','std3_only','fresh_prior_and_final_independent_K_exit0','original_approved_selected_type_and_body_and_other_five_verified','official_remote_readback_and_independent_cold_restore_still_required']:assert rec[k] is True
  assert rec['whole_U4_closed'] is False and rec['actual_changed_only_literal_path']=='LR' and rec['actual_module']==n and rec['actual_parent_sha256']==PARENT and table[n+'.olean']==j['actual_raw_sha256']==rec['actual_raw_sha256'] and z.getmember(n+'.olean').size==rec['actual_raw_bytes']==j['actual_raw_bytes']
  assert rec['exact_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{n}.after'
  d='exact-runner-source/H3-U4-Reviewed-Generic-Original-Donor-788-Actual-Latest-R4T-Root-589-Sparse-Raws-Single-Native-Runner-Two-Strict-Core-Dec29.tar.xz'
  for k,h in [('logs/EXACT-APPROVED-FINAL-DONOR-REVIEW.json',DONOR),('logs/EXACT-APPROVED-CHAIN-REVIEW.json',CHAIN),('logs/APPROVED-LATEST-PRIOR-SPEC.json',PRIOR_SPEC),('logs/APPROVED-LATEST-PRIOR-RECEIPT.json',PRIOR_RECEIPT),(d,SRC),('logs/actual-approved-new-816-source-supplement.tar.xz','93c86771184f028aa82cbb0901aaa1cce39b6311764dfea81f239896b574ea8c'),('logs/actual-approved-new-838-source-supplement.tar.xz','99568c19ceb21f01b903af66e61206c8f7c4318dfa065b16b9413561bb28206d'),('logs/actual-corrected-producer-source.sh','87cfb81ae97c8c9b667cfaeb26358f8b215d57d3ae37c065b94d441e2d7e075a'),('logs/actual-adopted-LLR-hook-source.tar.xz','b452b1eea3beb686fa1f58e77270021f9255080002a78cde0f2c77e1a1df76bf'),('logs/ACTUAL-SEPARATE-OLD-R4T-PARENT-K-RECEIPT.json','5681b66fa2ba4fade1de4893f6ac1756180c97b42f1fb567bafeec076936ebc5'),('logs/actual-one-phase28-semantic-core-source-and-receipts.tar.xz','704c8f5f7c61ad3d5c27e25ef7d8917f8f44ff7f21e1e06ea9cfff42f2963c1d')]:assert table[k]==h
  prior=json.load(z.extractfile('logs/APPROVED-LATEST-PRIOR-RECEIPT.json'));old=json.load(z.extractfile('logs/ACTUAL-SEPARATE-OLD-R4T-PARENT-K-RECEIPT.json'));assert prior['raw_sha256']==PARENT and prior['actual_module']=='NativeFiveAfterActualOriginalSecondHighRightSevenThrough184Width3499Dec29' and prior['independent_K_exit0'] and prior['changed_path']=='LLR' and prior['other_five_literal_identical'] and prior['actual_parent']['sha256']=='53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c' and old['actual_raw_sha256']=='53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c' and old['fresh_prior_and_final_independent_K_exit0']
  norm=json.load(z.extractfile('logs/actual-normalized-only-optional-Cli-search-path.json'));assert norm['required_standard_Cli_module_count']==0 and len(norm['exact_omitted'])<=1 and all(p.endswith('/mathlib/.lake/packages/Cli/.lake/build/lib/lean')for p in norm['exact_omitted']) and all(x and P(x).is_absolute() for x in norm['all_unchanged_existing_paths'])
  st=z.extractfile('logs/stock.log').read().decode();audit=z.extractfile('logs/raw-audit.log').read().decode();pk=z.extractfile('logs/prior-K.log').read().decode();fk=z.extractfile('logs/final-K.log').read().decode()
  assert rec['reviewed_existing_native_theorem_semantic_reuse_count']==1 and rec['reviewed_existing_native_theorem_name']=='RectangularH3.H3Split28.common_phase' and rec['foreign_proof_full_ci_body_differs'] and rec['native_exact_original_proposition_temporary_kernel_witness_checked']
  pin=json.load(z.extractfile('logs/ACTUAL-ONE-PHASE28-SEMANTIC-RAW-PRECHECK.json'));assert pin['theorem']=='RectangularH3.H3Split28.common_phase' and pin['native_sha']=='0b845f525d2eea5b7a3153ea9322e321be9024a8f8046948a0a331b34820f2ba' and pin['foreign_sha']=='e37eeaccdeda0f4cba3d04f998be42395fbabb7ac0a86e7660034f7b50a6cddf'
  rr=z.extractfile('raw-selection/'+n+'.olean.semantic_reuse.tsv').read().decode().splitlines();expected=['APPROVED_THEOREM_SEMANTIC_REUSE_NOT_FULL_CI_EQUAL','RectangularH3.H3Split28.common_phase','Phase28','0b845f525d2eea5b7a3153ea9322e321be9024a8f8046948a0a331b34820f2ba','Phase738','e37eeaccdeda0f4cba3d04f998be42395fbabb7ac0a86e7660034f7b50a6cddf','EXACT_ALPHA_PROP_KERNEL_DOCHECK_TRUE'];assert len(rr)==1 and rr[0].split('\t')==expected
  assert 'ACTUAL_PHASE28_NATIVE_PROOF_EXACT_PHASE738_PROP_DOCKECK_TRUE RectangularH3.H3Split28.common_phase' in st and 'ACTUAL_EXACT_ONE_REVIEWED_PHASE28_THEOREM_SEMANTIC_REUSE_WITH_NEW_ORIGINAL_BODIES_FULL_CI_KERNEL_REPLAY' in st
  for text in ['ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY','ACTUAL_NATIVE_FOURTH_ONLY_LR_OTHER_FIVE_LITERAL_IDENTICAL','ACTUAL_APPROVED_ORIGINAL_DONOR_NATIVE_LR_SAVED_AWAITS_EXACT_AUDIT_AND_INDEPENDENT_K']:assert text in st
  assert 'INDEPENDENT_ACTUAL_FOURTH_LR_APPROVED_DONOR_OTHER_FIVE_LITERAL_IDENTICAL' in audit and 'RectangularH3.Upper.Ridge.reduced838' in audit
  assert 'replaying '+n in fk and 'replaying '+rec['actual_parent_module'] in pk
  assert 'sorryAx' not in st and not any(q in fk for q in ('error:','sorryAx','panic:','Lean.ofReduceBool'))
  for k in ['raw-selection/'+n+'.olean.selected.tsv','raw-selection/'+n+'.olean.compared.tsv','raw-selection/'+n+'.olean.boundary.tsv','actual-approved-donor/approved-latest-original-provider-catalog.json','actual-selection/native-union-report.json']:assert k in table
 print('ACTUAL_838_ROOT_CANDIDATE_PRECHECK',n,j['actual_raw_sha256'],j['archive_bytes'],j['inner_sha_count'],flush=True)
 return j,rec,arc,r
def current_parent(head):
 m=json.loads(pubraw(head,base+'/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'));ks=[k for k,v in m.items()if k.startswith('current_counts_')and isinstance(v,dict)and 'raw'in v];r=m[max(ks)]
 assert int(m['revision'])>=665 and r['raw']==PARENT and r['whole_inputs_closed']==4 and 'U4'in r['remaining'],('official parent changed; artifact retained; no publish',r.get('raw'))
 return m['revision']
def publish(out,token):
 j,rec,arc,ready=check_stage(out)
 ref='git/ref/heads/'+urllib.parse.quote(branch,safe='')
 head=api(ref,token=token)['object']['sha'];rev=current_parent(head);tree0=api('git/commits/'+head,token=token)['tree']['sha']
 run=os.environ['GITHUB_RUN_ID'];assert run.isdigit()
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-Original-Donor838-OnePhase28-'+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual root candidate strict/source+stock/fullCI/exact type+independent prior and final K verified; publisher custody only; official manifest/root still needs separate fresh restore and root adoption','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_sha_count'],'parts':parts,'root_review_source_pack_sha':SRC,'actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':False}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve exact actual native U4 original donor838 root candidate; no adoption yet','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_838_REMOTE_CUSTODY_ONLY',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
