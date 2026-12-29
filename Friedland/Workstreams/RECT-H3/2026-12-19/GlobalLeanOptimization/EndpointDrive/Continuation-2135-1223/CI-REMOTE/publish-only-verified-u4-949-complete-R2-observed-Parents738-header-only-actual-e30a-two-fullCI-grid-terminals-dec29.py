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
 ready=out/'SEPARATE_PUBLISHER_RETURN_READY.json';j=json.load(open(ready));n=j['actual_module'];assert n=='NativeFourAfterExactOriginalFourth949CompleteOnVerifiedLatestCurrentDec29'
 assert j['official_previous_exact_parent_sha']==PARENT and j['whole_U4_closed'] is True and j['actual_closed_candidate_not_official_adopted'] is True and j['root_review_and_remote_readback_fresh_restore_required'] is True
 arc=out/j['return_archive'];assert arc.name==n+'.tar.xz' and arc.is_file() and arc.stat().st_size==j['archive_bytes'] and hf(arc)==j['archive_sha256']
 with tarfile.open(arc)as z:
  b=z.extractfile('SHA256SUMS').read();table={f:h for h,f in[l.split('  ',1)for l in b.decode().splitlines()]};assert len(table)==j['inner_sha_count'] and set(z.getnames())==set(table)|{'SHA256SUMS'}
  for f,h in sorted(table.items()):
   p=P(f);assert not p.is_absolute() and '..'not in p.parts and z.getmember(f).isfile();assert hashlib.file_digest(z.extractfile(f),'sha256').hexdigest()==h,('member SHA',f)
  rd=lambda f:json.load(z.extractfile(f))
  txt=lambda f:z.extractfile(f).read().decode()
  rec=rd('logs/ACTUAL-READY-FOR-ROOT-REVIEW-NOT-YET-REMOTE.json')
  for k in ['actual_accepted','stock_doCheck_true','std3_only','fresh_prior_and_final_independent_K_exit0','original_approved_selected_type_and_body_and_other_five_verified','official_remote_readback_and_independent_cold_restore_still_required','actual_reviewed_native_initial4_terminal_exact_fullCI_and_new_kernel_witness','old_Flow_data_modules_not_reached']:assert rec[k] is True
  assert rec['whole_U4_closed'] is True and rec['actual_original_fourth949_complete_LR_removed'] is True and rec['actual_two_fullCI_grid_native_witnesses_count']==2 and rec['actual_phase28_old_witness_replayed'] is False and rec['actual_phase28_prior_witness_reuse_count']in (0,1)and rec['actual_current_raw_candidate_inventory_exact_before_stock'] is True and rec['actual_stock_all_reached_native_and_original_fullCI_checked'] is True
  assert rec['actual_changed_only_literal_path']=='LR' and rec['actual_module']==n and rec['actual_parent_sha256']==PARENT and table[n+'.olean']==j['actual_raw_sha256']==rec['actual_raw_sha256'] and z.getmember(n+'.olean').size==rec['actual_raw_bytes']==j['actual_raw_bytes']
  assert rec['exact_type']==f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{n}.after'
  source='exact-runner-source/H3-U4-Actual-Original-Complete-Fourth949-Exact-1053-Selected-Raws-Two-FullCI-Grid-Terminals-Native-LR-Remove-Source-Delta-Dec29.tar.xz'
  for k,h in [('logs/EXACT-APPROVED-FINAL-DONOR-REVIEW.json',DONOR),('logs/EXACT-APPROVED-CHAIN-REVIEW.json',CHAIN),('logs/APPROVED-LATEST-PRIOR-SPEC.json',PRIOR_SPEC),('logs/APPROVED-LATEST-PRIOR-RECEIPT.json',PRIOR_RECEIPT),(source,SRC),('logs/actual-corrected-producer-source.sh','87cfb81ae97c8c9b667cfaeb26358f8b215d57d3ae37c065b94d441e2d7e075a'),('logs/actual-adopted-LLR-hook-source.tar.xz','b452b1eea3beb686fa1f58e77270021f9255080002a78cde0f2c77e1a1df76bf'),('logs/actual-exact865-source-MANIFEST.json','068f50efced8ec30d92790f431a5a5940f5498ff0a9188e77e9d63959613392f')]:assert table[k]==h
  merge=rd('logs/ACTUAL-R2-BASE-PLUS-DELTA-MERGE-RECEIPT.json')
  assert merge['base_source_archive_sha256']=='30b8ed8a4fbbb3db04cdb4b3812dfe4e4ff250eef8d182aeabb428fbb79b0b50' and merge['R2_delta_sha256']=='59dfc17bb695df28e62d463372d1dfcfefa5ff6a81ac8c31a4401b7d90b2b70e'
  assert merge['old_receiver_sha256']=='f440784403e549a48982034ad07883f841878aac3da829ec0e0adc88681f932c' and merge['new_receiver_sha256']=='a8432bf482e7b37b968f670224bc3baec191f5228e30d795efa79d49ff163d71'
  assert merge['merged_source_SHA256SUMS_sha256']=='e4a3e1fb489381bb4b7b022716cd65cc32c968f308261907ae20d47e03d1c766' and merge['merged_source_member_count']==42 and merge['R2_local_fixture_receipt_verified'] is True and merge['no_new_or_old_proof_replayed_by_merge'] is True
  latest=rd('logs/ACTUAL-949-BASE-R1-R2-LATEST-DELTA-MERGE-RECEIPT.json')
  assert latest['base_R1_archive_sha256']=='30b8ed8a4fbbb3db04cdb4b3812dfe4e4ff250eef8d182aeabb428fbb79b0b50' and latest['base_R2_delta_sha256']=='59dfc17bb695df28e62d463372d1dfcfefa5ff6a81ac8c31a4401b7d90b2b70e' and latest['latest_949_source_delta_sha256']==SRC
  assert latest['latest_949_exact_donor_review_sha256']==DONOR and latest['latest_949_exact_graph_sha256']==CHAIN and latest['merged_source_member_count']==110 and latest['actual_1053_raw_fixture_python_all_pass'] is True and latest['old_geometry_and_native_proof_replayed_by_merge'] is False
  assert table['logs/actual-exact949-source-MANIFEST.json']=='e575a20e54e7156e86d1948e811f0348846306d20baa5280343355185d83f8af'
  assert table['logs/actual-949-R2-historical-header-only-source-delta.tar.xz']=='270b1b1162196c5f37705fa457937e22c6ee859ab975d8a41a3bbb4c94f619d2'
  r2=rd('logs/ACTUAL-949-R2-OBSERVED-ONLY-SOURCE-MERGE-RECEIPT.json');assert r2['base_110_source_ledger_sha256']=='67c5778c2ad9c9217cb0952f1e6e02f98ea51f82f47011da58146b89c37b1688' and r2['r2_patch_archive_sha256']=='270b1b1162196c5f37705fa457937e22c6ee859ab975d8a41a3bbb4c94f619d2' and r2['merged_source_member_count']==120 and r2['old_actual_1053_original_SHA_headers_fixture_pass'] is True and r2['historical_Parents738_not_selected_and_old_ten_fixed_Mathlib_union_preserved'] is True
  assert 'READY_FOR_CONDITIONAL_ORIGINAL_SELECTION_ONLY' in txt('logs/actual-949-R2-Freeze-union.log')
  prior=rd('logs/APPROVED-LATEST-PRIOR-RECEIPT.json')
  assert prior['actual_raw_sha256']==PARENT and prior['actual_module']=='NativeFiveAfterActualOriginalSquareAndDedicatedSecondLeftOnActualHighRight184Dec29' and prior['actual_final_independent_K_exit0'] and prior['actual_changed_literal_path']=='LLL'and prior['other_five_literal_identical'] and prior['actual_parent_sha256']=='0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89'
  norm=rd('logs/actual-normalized-only-optional-Cli-search-path.json');assert norm['required_standard_Cli_module_count']==0 and len(norm['exact_omitted'])<=1 and all(p.endswith('/mathlib/.lake/packages/Cli/.lake/build/lib/lean')for p in norm['exact_omitted'])and all(x and P(x).is_absolute()for x in norm['all_unchanged_existing_paths'])
  pin=rd('logs/ACTUAL-INITIAL4-AND-PRIOR-PHASE28-PIN-PRECHECK.json');assert pin['prior_actual_phase28_witness_sha256']=='339106c2b26152ec043ea6d7877510ab102685291881b9c1f529b56bcbc7cb32' and pin['old_phase28_witness_replayed'] is False
  assert pin['exact_physical_only']['FourGap43']['native_raw_sha256']=='955535049e8d0d97c586e01df4e3cc830854ba6d8843357618f0194a7300cffa'and pin['exact_physical_only']['FourGap43']['foreign_raw_sha256']=='4aed6e5ae805328bde458a2d8504793e00041b1d29a8bc96d039562c17827571'
  assert pin['exact_physical_only']['Phase28']['native_raw_sha256']=='0b845f525d2eea5b7a3153ea9322e321be9024a8f8046948a0a331b34820f2ba'and pin['exact_physical_only']['Phase28']['foreign_raw_sha256']=='e37eeaccdeda0f4cba3d04f998be42395fbabb7ac0a86e7660034f7b50a6cddf'
  st=txt('logs/stock.log');audit=txt('logs/raw-audit.log');pk=txt('logs/prior-K.log');fk=txt('logs/final-K.log')
  inv=rd('logs/ACTUAL-949-CURRENT-NATIVE-CANDIDATE-INVENTORY-GATE.json');assert inv['actual_different_raw_pairs']==330 and inv['actual_different_raw_candidate_names']==2779 and inv['actual_sameSHA_names']==167 and inv['actual_stock_all_reached_decl_full_CI_mandatory'] is True and inv['actual_Lean_CI_acceptance_not_claimed'] is True
  assert 'ACTUAL_REACHED_OLD_FULL_CI_STOCK_REPLAY'in st and 'ACTUAL_EXACT_INITIAL4_AND_TWO_FULL_CI_GRID_TERMINALS_ONLY_NEW_ORIGINAL_BODIES_FULL_CI_KERNEL_REPLAY'in st
  init=txt('raw-selection/'+n+'.olean.initial4_terminal.tsv').splitlines();assert len(init)==1 and init[0].split('\t')==['APPROVED_EXACT_NATIVE_INITIAL4_TERMINAL_FULL_CI_EQUAL','RectangularH3.V24Central.initial4','FourGap43','955535049e8d0d97c586e01df4e3cc830854ba6d8843357618f0194a7300cffa','4aed6e5ae805328bde458a2d8504793e00041b1d29a8bc96d039562c17827571','EXACT_PROP_23_TYPE_DEPS_KERNEL_DOCHECK_TRUE']
  phase=[x for x in txt('raw-selection/'+n+'.olean.semantic_reuse.tsv').splitlines()if x];assert not phase and rec['actual_phase28_prior_witness_reuse_count']==0
  terms=txt('raw-selection/'+n+'.olean.two_grid_terminals.tsv').splitlines();assert len(terms)==2 and all('EXACT_TYPE_KERNEL_DOCHECK_TRUE_STD3'in x for x in terms) and {x.split('\t')[1]for x in terms}=={'RectangularH3.CentralC54.grid','RectangularH3.H3Split28.grid'}
  grid=rd('logs/ACTUAL-TWO-GRID-FULLCI-RAW-PIN-PRECHECK.json')['only_two_fullCI_grid_theorems'];assert set(grid)=={'RectangularH3.CentralC54.grid','RectangularH3.H3Split28.grid'}
  for name,v in grid.items():
   assert 'ACTUAL_NATIVE_FULL_CI_GRID_TERMINAL_EXACT_PROP_DOCKECK_TRUE '+name in st
  for t in ['ACTUAL_NATIVE_INITIAL4_FULL_CI_TERMINAL_EXACT_PROP_DOCKECK_TRUE','ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY','ACTUAL_NATIVE_COMPLETE_FOURTH_ONLY_LR_REMOVED_OTHER_FIVE_LITERAL_IDENTICAL','ACTUAL_APPROVED_ORIGINAL_CLOSED_FOURTH949_NATIVE_LR_REMOVED_AWAITS_EXACT_AUDIT_AND_INDEPENDENT_K']:assert t in st
  assert 'INDEPENDENT_ACTUAL_COMPLETE_FOURTH949_LR_REMOVED_OTHER_FIVE_LITERAL_IDENTICAL'in audit and 'RectangularH3.Upper.Ridge.fourth949'in audit
  assert 'replaying '+rec['actual_parent_module']in pk and 'replaying '+n in fk
  selected=txt('raw-selection/'+n+'.olean.selected.tsv').splitlines();assert not any(x.split('\t')[0]in ['FCBanks43','Flow738','Sums737','Terms738','Parents738','V24Degree']or x.split('\t')[-1]in ['RectangularH3.H3Split28.common_phase','RectangularH3.V24Central.initial4','RectangularH3.CentralC54.grid','RectangularH3.H3Split28.grid']for x in selected)
  r=rd('logs/EXACT-ORIGINAL-DONOR-REVIEW-SUPPORT.json');assert len(r['all_raw_receipts'])==1053 and r['graph_sha256']==CHAIN and r['exact_physical_selection_only'] is True
  freeze=rd('actual-selection/native-union-report.json');assert not freeze['unresolved']and not freeze['unresolved_target_native_roots']and not freeze['unconfirmed_actual683_mathlib_eight']
 print('ACTUAL_949_ROOT_CANDIDATE_PRECHECK',n,j['actual_raw_sha256'],j['archive_bytes'],j['inner_sha_count'],flush=True)
 return j,rec,arc,ready
def current_parent(head):
 m=json.loads(pubraw(head,base+'/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'));ks=[k for k,v in m.items()if k.startswith('current_counts_')and isinstance(v,dict)and 'raw'in v];r=m[max(ks)]
 assert int(m['revision'])>=669 and r['raw']==PARENT and r['whole_inputs_closed']==4 and 'U4'in r['remaining'],('official parent changed; artifact retained; no publish',r.get('raw'))
 return m['revision']
def publish(out,token):
 j,rec,arc,ready=check_stage(out)
 ref='git/ref/heads/'+urllib.parse.quote(branch,safe='')
 head=api(ref,token=token)['object']['sha'];rev=current_parent(head);tree0=api('git/commits/'+head,token=token)['tree']['sha']
 run=os.environ['GITHUB_RUN_ID'];assert run.isdigit()
 dest=base+'/CI-REMOTE/Returns/Actual-Native-U4-Original-Donor949-R2-Header-Only-Complete-'+run+'-'+j['archive_sha256']+'/'
 blobs=[];parts=[];verify=[]
 def put(path,b):
  h=gid(b);q=api('git/blobs','POST',{'encoding':'base64','content':base64.b64encode(b).decode()},token)
  assert q['sha']==h;blobs.append({'path':path,'mode':'100644','type':'blob','sha':h});verify.append((path,H(b),len(b)));return h
 with arc.open('rb')as f:
  i=0
  while b:=f.read(1000000):
   path=dest+arc.name+'.part%03d'%i;g=put(path,b);parts.append({'path':path,'sha256':H(b),'git_blob':g,'bytes':len(b)});i+=1
 manifest={'status':'Actual root candidate strict/source+stock/fullCI/exact type+independent prior and final K verified; publisher custody only; official manifest/root still needs separate fresh restore and root adoption','actual_stage':rec,'original_parent_manifest_revision_at_publication':rev,'archive':arc.name,'archive_bytes':j['archive_bytes'],'archive_sha256':j['archive_sha256'],'archive_member_count':j['inner_sha_count'],'parts':parts,'root_review_source_pack_sha':SRC,'actual_approved_donor_review_sha':DONOR,'actual_approved_chain_review_sha':CHAIN,'run_id':run,'whole_U4_closed':True,'actual_closed_candidate_not_official_adopted':True}
 mb=(json.dumps(manifest,sort_keys=True,indent=2)+'\n').encode();put(dest+'MANIFEST.json',mb);put(dest+'SEPARATE_PUBLISHER_RETURN_READY.json',ready.read_bytes())
 # No force, no mutation of any existing file, and no official pointer/manifest edit.
 assert api(ref,token=token)['object']['sha']==head,'branch moved; candidate artifact retained for later publication';current_parent(head)
 nt=api('git/trees','POST',{'base_tree':tree0,'tree':blobs},token)['sha']
 co=api('git/commits','POST',{'message':'Preserve exact actual native U4 original donor949 root candidate; no adoption yet','tree':nt,'parents':[head]},token)['sha']
 assert api(ref,token=token)['object']['sha']==head,'branch moved before CAS; no force'
 api('git/refs/heads/'+urllib.parse.quote(branch,safe=''),'PATCH',{'sha':co,'force':False},token,retries=1)
 # Full immutable public readback, independent of current branch moving after push.
 hasher=hashlib.sha256();size=0
 for x in parts:
  b=pubraw(co,x['path']);assert H(b)==x['sha256'] and len(b)==x['bytes'] and gid(b)==x['git_blob'];hasher.update(b);size+=len(b)
 assert size==j['archive_bytes'] and hasher.hexdigest()==j['archive_sha256']
 for p,h,n in verify[len(parts):]:
  b=pubraw(co,p);assert H(b)==h and len(b)==n
 print('ACTUAL_NATIVE_U4_949_REMOTE_CUSTODY_ONLY',co,dest,H(mb),j['archive_sha256'],len(parts),flush=True)
if __name__=='__main__':
 f=P(sys.argv[1]);check_stage(f)
 if len(sys.argv)>2 and sys.argv[2]=='--check-only':sys.exit(0)
 token=os.environ.get('GH_TOKEN');assert token,'separate publisher token required'
 publish(f,token)
