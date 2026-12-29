#!/usr/bin/env bash
# Exact one-cold source transport and actual inventory + first original SCC selected proof only; no native root or token.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_REF_NAME:?}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
R=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 3 --retry-connrefused --connect-timeout 30 --max-time "${3:-180}" "$1" -o "$2"; }
latest_native_guard() {
  python3 - <<'PYHIST'
import urllib.request,json,hashlib,os,re
repo='miracleyacchi-lab/open-math-research';branch='research/rect-h3-global-lean-plan-20261219'
mp='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json'
raw='https://raw.githubusercontent.com/'+repo+'/'
def get(ref):
 with urllib.request.urlopen(urllib.request.Request(raw+ref+'/'+mp,headers={'User-Agent':'H3-U4-historical-e30-raw-guard-no-anonymous-REST','Cache-Control':'no-cache'}),timeout=40)as f:b=f.read()
 return json.loads(b),hashlib.sha256(b).hexdigest()
def root(m):return m[max(k for k,v in m.items()if k.startswith('current_counts_')and isinstance(v,dict)and 'raw'in v)]
historical,hsha=get('14edd35647f4db41a20f40f905e4a638f5d20c03');h=root(historical)
assert hsha=='0e33e2747f313eb25e4f49f0179c5452ed7c85b6104fcd9f64d1addb521694b0' and int(historical['revision'])==682 and h['raw']=='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898'
activation=os.environ['GITHUB_SHA'];assert re.fullmatch(r'[0-9a-f]{40}',activation)
m,aSha=get(activation);a=m['current_work_root']['object_sha256'];assert int(m['revision'])>=685 and re.fullmatch(r'[0-9a-f]{64}',a) and 'U4'in m['remaining_nine_inputs'],('activation official manifest rolled back or U4 already closed',m['revision'],a)
# Use verified public raw refs/heads branch path, never anonymous REST Git ref endpoint.
live,lsha=get('refs/heads/'+branch);r=live['current_work_root']['object_sha256'];assert int(live['revision'])>=int(m['revision']) and re.fullmatch(r'[0-9a-f]{64}',r) and 'U4'in live['remaining_nine_inputs'],('current U4 already closed or manifest older than activation, failclosed',live['revision'],r)
print('ACTUAL_HISTORICAL_E30_PUBLIC_RAW_GUARD_NO_ANONYMOUS_REST',activation,aSha,m['revision'],lsha,live['revision'],r,flush=True)
PYHIST
}
latest_native_guard
base="$RUNNER_TEMP/h3-u4-949-direct-original-base-R1-R2-$GITHUB_RUN_ID";mkdir "$base";cd "$base"
# One pinned public source-only packet with all approved generic core strict receipts.
GIT_SOURCE='a0729c44b71c291edd61aeccd92ab485dfd6b8d1'
get "$raw/$GIT_SOURCE/$R/u4-generic-approved-strongest788-exact-latest-runner-dec29/SOURCE-MANIFEST.json" "$base/generic-MANIFEST.json"
printf '%s  %s\n' 'a9c2ffe8f96595d77af523a3b8af5d724a0462535a194faf07f545d7c1762a0a' "$base/generic-MANIFEST.json"|sha256sum -c -
python3 - "$base" "$GIT_SOURCE" <<'PY'
import sys,json,pathlib,urllib.request,time,hashlib,io,tarfile
d=pathlib.Path(sys.argv[1]);c=sys.argv[2];j=json.load(open(d/'generic-MANIFEST.json'));H=lambda b:hashlib.sha256(b).hexdigest();parts=[]
for q in j['parts']:
 for k in range(3):
  try:
   with urllib.request.urlopen('https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+q['path'],timeout=45)as f:b=f.read()
   break
  except Exception:
   if k==2:raise
   time.sleep(k+1)
 assert len(b)==q['bytes'] and H(b)==q['sha256'];parts.append(b)
b=b''.join(parts);assert H(b)==j['sha256']=='345daa5652b31df73f1c8cbf6d93c4aad9c241ebdc4bb84f3243c2f65dd8f089' and len(b)==431228;(d/'generic-runner.tar.xz').write_bytes(b);out=d/'generic';out.mkdir()
with tarfile.open(fileobj=io.BytesIO(b))as t:
 h={n:s for s,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(h)==49 and set(t.getnames())==set(h)|{'SHA256SUMS'}
 for n,s in h.items():
  p=pathlib.Path(n);assert not p.is_absolute()and '..'not in p.parts and t.getmember(n).isfile()
  a=t.extractfile(n).read();assert H(a)==s
  dest=out/p;dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(a)
 (out/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PY
ME="$base/generic";(cd "$ME";sha256sum -c --quiet SHA256SUMS)
get "$raw/$GIT_SOURCE/$R/u4-generic-approved-strongest788-exact-latest-runner-dec29/ACTIVATION-ROOT-REVIEW-NO-TRIGGER.json" "$base/ACTIVATION-ROOT-REVIEW-NO-TRIGGER.json"
printf '%s  %s\n' 'd751cb3218edb0612003974c7467f3d2cfc4f52cc36a333e7c1d5829fcbef3eb' "$base/ACTIVATION-ROOT-REVIEW-NO-TRIGGER.json"|sha256sum -c -
# Exact new metadata/source-only packet, no old geometry or old proof rerun.
: "${GITHUB_SHA:?}"
get "$raw/$GITHUB_SHA/$R/u4-direct865-exact-e30a-native-initial4-and-prior-phase28-ci-preaudit-dec29/MANIFEST.json" "$base/exact865-source-MANIFEST.json"
printf '%s  %s\n' '068f50efced8ec30d92790f431a5a5940f5498ff0a9188e77e9d63959613392f' "$base/exact865-source-MANIFEST.json"|sha256sum -c -
python3 - "$base" "$GITHUB_SHA" <<'PY865'
import sys,pathlib,hashlib,json,tarfile,io,urllib.request,time
b=pathlib.Path(sys.argv[1]);c=sys.argv[2];H=lambda x:hashlib.sha256(x).hexdigest();q=json.load(open(b/'exact865-source-MANIFEST.json'));parts=[]
assert q['archive_sha256']=='30b8ed8a4fbbb3db04cdb4b3812dfe4e4ff250eef8d182aeabb428fbb79b0b50' and q['archive_bytes']==1731708 and q['inner_count']==42 and len(q['parts'])==14
for x in q['parts']:
 for k in range(3):
  try:
   with urllib.request.urlopen('https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+x['path'],timeout=60)as f:p=f.read(x['bytes']+1)
   break
  except OSError:
   if k==2:raise
   time.sleep(k+1)
 assert len(p)==x['bytes'] and H(p)==x['sha256'] and hashlib.sha1(f'blob {len(p)}\0'.encode()+p).hexdigest()==x['git_blob']
 parts.append(p)
a=b''.join(parts);assert len(a)==1731708 and H(a)=='30b8ed8a4fbbb3db04cdb4b3812dfe4e4ff250eef8d182aeabb428fbb79b0b50';(b/q['archive']).write_bytes(a);d=b/'exact865-source';d.mkdir()
with tarfile.open(fileobj=io.BytesIO(a))as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==42 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 for n,h in rows.items():
  p=pathlib.Path(n);assert p.name==n and t.getmember(n).isfile();v=t.extractfile(n).read();assert H(v)==h;(d/n).write_bytes(v)
 (d/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PY865
export H3_EXACT865_SOURCE_DIR="$base/exact865-source"
export H3_EXACT865_SOURCE_PACK="$base/H3-U4-Actual-Original-Root865-Exact-Selected-811-Raws-Native-Initial4-Phase28-Witness-Exhaustive-CI-Preaudit-Current-E30a-Source-Only-Dec29.tar.xz"
export H3_EXACT865_SOURCE_SHA=30b8ed8a4fbbb3db04cdb4b3812dfe4e4ff250eef8d182aeabb428fbb79b0b50
# R2 only observed missing import collections; preserve complete R1 base archive, no replacement of original source.
export H3_ORIGINAL_865_BASE_SOURCE_PACK="$H3_EXACT865_SOURCE_PACK"
export H3_ORIGINAL_865_BASE_SOURCE_DIR="$H3_EXACT865_SOURCE_DIR"
get "$raw/$GITHUB_SHA/$R/H3-U4-Root865-R2-Observed-Collections-Import-Exact811-Raw-Fixture-Real-12-Raw-CI-Preaudit-Delta-Only-Dec29.tar.xz" "$base/H3-U4-Root865-R2-Observed-Collections-Import-Exact811-Raw-Fixture-Real-12-Raw-CI-Preaudit-Delta-Only-Dec29.tar.xz"
printf '%s  %s\n' '59dfc17bb695df28e62d463372d1dfcfefa5ff6a81ac8c31a4401b7d90b2b70e' "$base/H3-U4-Root865-R2-Observed-Collections-Import-Exact811-Raw-Fixture-Real-12-Raw-CI-Preaudit-Delta-Only-Dec29.tar.xz"|sha256sum -c -
python3 - "$H3_ORIGINAL_865_BASE_SOURCE_DIR" "$base/H3-U4-Root865-R2-Observed-Collections-Import-Exact811-Raw-Fixture-Real-12-Raw-CI-Preaudit-Delta-Only-Dec29.tar.xz" "$base/exact865-source-R2" "$base/ACTUAL-R2-BASE-PLUS-DELTA-MERGE-RECEIPT.json" <<'PYR2MERGE'
import sys,pathlib,hashlib,tarfile,shutil,json
base,delta,out,receipt=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest()
assert not out.exists() and H(delta.read_bytes())=='59dfc17bb695df28e62d463372d1dfcfefa5ff6a81ac8c31a4401b7d90b2b70e' and len(delta.read_bytes())==12656
with tarfile.open(delta)as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==14 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 data={}
 for n,h in rows.items():
  assert pathlib.Path(n).name==n and t.getmember(n).isfile();b=t.extractfile(n).read();assert H(b)==h;data[n]=b
 review=json.loads(data['R2-EXACT-ONE-OBSERVED-IMPORT-ONLY-MERGE-REVIEW.json']);assert H(data['R2-EXACT-ONE-OBSERVED-IMPORT-ONLY-MERGE-REVIEW.json'])=='ccde6927bc7b54f7d3ae1bc2d18e3fd290674a0f97e52fe2b9b21cb5b837625f'
 assert review['source_file_only_changed']=='ReceiveOnlyExactDirect865ReachedOriginalsBySHA.py' and review['R2_actual_811_fixture_SHA_verified'] and review['R2_actual_12_native_raw_known_fixture_metadata_CI_conflicts']==0 and not review['new_or_old_proof_replayed']
 ledger=(base/'SHA256SUMS').read_bytes();assert H(ledger)==review['base_source_ledger_sha256']
 oldname=review['source_file_only_changed'];old=(base/oldname).read_bytes();new=data[oldname]
 assert H(old)=='f440784403e549a48982034ad07883f841878aac3da829ec0e0adc88681f932c'and H(new)=='a8432bf482e7b37b968f670224bc3baec191f5228e30d795efa79d49ff163d71'
 token=b'import sys,os,json,hashlib,io,zipfile,urllib.request,time,functools,shutil,re'
 assert old.count(token)==1 and old.replace(token,token+b',collections')==new
 merged=ledger.replace(H(old).encode()+b'  '+oldname.encode(),H(new).encode()+b'  '+oldname.encode());assert merged==data['R2-MERGED-BASE-SHA256SUMS'] and H(merged)=='e4a3e1fb489381bb4b7b022716cd65cc32c968f308261907ae20d47e03d1c766'
 shutil.copytree(base,out);(out/oldname).write_bytes(new);(out/'SHA256SUMS').write_bytes(merged)
 newrows={n:h for h,n in[l.split('  ',1)for l in merged.decode().splitlines()]};assert len(newrows)==42 and all(H((out/n).read_bytes())==h for n,h in newrows.items())
 (receipt).write_text(json.dumps({'status':'exact R1 base plus observed R2 receiver import only; all42 merged source hashes verified, base unchanged; not proof','base_source_archive_sha256':review['base_source_archive_sha256'],'R2_delta_sha256':H(delta.read_bytes()),'old_receiver_sha256':H(old),'new_receiver_sha256':H(new),'merged_source_SHA256SUMS_sha256':H(merged),'merged_source_member_count':len(newrows),'R2_local_fixture_receipt_verified':True,'no_new_or_old_proof_replayed_by_merge':True},sort_keys=True,indent=2)+'\n')
 print('ACTUAL_865_R2_EXACT_BASE_DELTA_ONE_IMPORT_MERGE_ALL42_SHA',flush=True)
PYR2MERGE
export H3_EXACT865_SOURCE_DIR="$base/exact865-source-R2"
export H3_EXACT865_SOURCE_PACK="$base/H3-U4-Root865-R2-Observed-Collections-Import-Exact811-Raw-Fixture-Real-12-Raw-CI-Preaudit-Delta-Only-Dec29.tar.xz"
export H3_EXACT865_SOURCE_SHA=59dfc17bb695df28e62d463372d1dfcfefa5ff6a81ac8c31a4401b7d90b2b70e
# Latest direct original Root949 only. Preserve exact verified 865 R1/R2 sources
# and use them for physical recovery, selector, CI preaudit, not any old root graft.
export H3_PREVIOUS_R2_BASE_SOURCE_DIR="$H3_EXACT865_SOURCE_DIR"
get "$raw/$GITHUB_SHA/$R/u4-direct949-complete-exact-e30a-native-LR-remove-two-fullCI-grid-terminals-dec29/MANIFEST949.json" "$base/exact949-source-MANIFEST.json"
printf '%s  %s\n' 'e575a20e54e7156e86d1948e811f0348846306d20baa5280343355185d83f8af' "$base/exact949-source-MANIFEST.json"|sha256sum -c -
python3 - "$base" "$GITHUB_SHA" <<'PY949GET'
import sys,pathlib,hashlib,json,tarfile,io,urllib.request,time
b=pathlib.Path(sys.argv[1]);c=sys.argv[2];H=lambda x:hashlib.sha256(x).hexdigest();q=json.load(open(b/'exact949-source-MANIFEST.json'));parts=[]
assert q['archive_sha256']=='9d66c5cf88b31168039261d269bc6a68576a3c9bae3e93cb3c041213ec628fce' and q['archive_bytes']==3543680 and q['inner_count']==68 and len(q['parts'])==24
for x in q['parts']:
 for k in range(3):
  try:
   with urllib.request.urlopen('https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/'+c+'/'+x['path'],timeout=60)as f:p=f.read(x['bytes']+1)
   break
  except OSError:
   if k==2:raise
   time.sleep(k+1)
 assert len(p)==x['bytes'] and H(p)==x['sha256'] and hashlib.sha1(f'blob {len(p)}\0'.encode()+p).hexdigest()==x['git_blob']
 parts.append(p)
a=b''.join(parts);assert len(a)==3543680 and H(a)==q['archive_sha256'];(b/q['archive']).write_bytes(a)
PY949GET
export H3_EXACT949_SOURCE_PACK="$base/H3-U4-Actual-Original-Complete-Fourth949-Exact-1053-Selected-Raws-Two-FullCI-Grid-Terminals-Native-LR-Remove-Source-Delta-Dec29.tar.xz"
export H3_EXACT949_SOURCE_SHA=9d66c5cf88b31168039261d269bc6a68576a3c9bae3e93cb3c041213ec628fce
python3 - "$H3_PREVIOUS_R2_BASE_SOURCE_DIR" "$H3_EXACT949_SOURCE_PACK" "$base/exact949-source" "$base/ACTUAL-949-BASE-R1-R2-LATEST-DELTA-MERGE-RECEIPT.json" <<'PY949MERGE'
import pathlib,sys,hashlib,json,tarfile,shutil
base,delta,out,receipt=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest()
assert H(delta.read_bytes())=='9d66c5cf88b31168039261d269bc6a68576a3c9bae3e93cb3c041213ec628fce' and delta.stat().st_size==3543680
b=(base/'SHA256SUMS').read_bytes();assert H(b)=='e4a3e1fb489381bb4b7b022716cd65cc32c968f308261907ae20d47e03d1c766'
baseRows={n:h for h,n in[l.split('  ',1)for l in b.decode().splitlines()]};assert len(baseRows)==42 and all(H((base/n).read_bytes())==h for n,h in baseRows.items())
with tarfile.open(delta)as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==68 and set(t.getnames())==set(rows)|{'SHA256SUMS'} and not(set(rows)&set(baseRows))
 data={}
 for n,h in rows.items():
  assert pathlib.Path(n).name==n and t.getmember(n).isfile();v=t.extractfile(n).read();assert H(v)==h;data[n]=v
 review=json.loads(data['EXACT-949-COMPLETE-DIRECT-SOURCE-REVIEW-BASE-R1-R2-REUSE-NO-NATIVE-PROOF.json']);assert H(data['EXACT-949-COMPLETE-DIRECT-SOURCE-REVIEW-BASE-R1-R2-REUSE-NO-NATIVE-PROOF.json'])=='9aecf87c8c3f242dc787fc4248d161ed31402603375e150613816e2469611b38'
 assert review['actual_1053_raw_fixture_python_all_pass'] is True and review['actual_two_Lean_fullCI_metadata_checks_pass'] is True and review['actual_current_stock_fullCI_check_all_reached_still_required'] is True and review['required_original_raw_candidates']==1053
 old=(base/'ReceiveOnlyExactDirect865ReachedOriginalsBySHA.py').read_text();new=data['ReceiveOnlyExactDirectApprovedLatestReachedOriginalsBySHAR2ImportFixed.py'].decode()
 exp=old.replace("if k=='Root865':(final/'exact-actual-Root865.zip').write_bytes(v)","if k==p['final_original_archive_name']:(final/('exact-actual-'+k+'.zip')).write_bytes(v)").replace("zf('Root865')","zf(p['final_original_archive_name'])").replace('EXACT_DIRECT_865_SELECTED_RAW_BY_SHA_ONLY_NOT_NATIVE_ADOPTION','EXACT_DIRECT_LATEST_SELECTED_RAW_BY_SHA_ONLY_NOT_NATIVE_ADOPTION')
 assert new==exp and H(old.encode())==review['old_R2_receiver_sha256'] and H(new.encode())==review['new_generalized_receiver_sha256']
 assert not out.exists();shutil.copytree(base,out)
 for n,v in data.items():(out/n).write_bytes(v)
 allrows=baseRows|rows;ledger=''.join(h+'  '+n+'\n'for n,h in sorted(allrows.items())).encode();assert len(allrows)==110
 (out/'SHA256SUMS').write_bytes(ledger);assert all(H((out/n).read_bytes())==h for n,h in allrows.items())
 receipt.write_text(json.dumps({'status':'exact R1/R2 base plus latest direct949 new source delta, 110 merged hash files; no native proof','base_R1_archive_sha256':review['base_R1_archive_sha256'],'base_R2_delta_sha256':review['base_R2_delta_sha256'],'base_R2_merged_ledger_sha256':H(b),'latest_949_source_delta_sha256':H(delta.read_bytes()),'latest_949_exact_donor_review_sha256':review['latest_original_949_review_descriptor_sha256'],'latest_949_exact_graph_sha256':review['latest_original_949_graph_sha256'],'old_R2_receiver_sha256':review['old_R2_receiver_sha256'],'new_generalized_receiver_sha256':review['new_generalized_receiver_sha256'],'merged_source_ledger_sha256':H(ledger),'merged_source_member_count':len(allrows),'actual_1053_raw_fixture_python_all_pass':True,'old_geometry_and_native_proof_replayed_by_merge':False},sort_keys=True,indent=2)+'\n')
 print('ACTUAL_DIRECT949_BASE_R1_R2_LATEST_DELTA_MERGE_ALL110_SHA',flush=True)
PY949MERGE
export H3_EXACT949_SOURCE_DIR="$base/exact949-source"
# Observed R1 KeyError-only source delta: Parents738 is genuinely pruned. Preserve all
# old exact 3-header fixed Mathlib union via historical header metadata only, not raw.
export H3_COMPLETE949_BASE_SOURCE_DIR="$H3_EXACT949_SOURCE_DIR"
get "$raw/$GITHUB_SHA/$R/H3-U4-Complete949-R2-Observed-Pruned-Parents738-Historical-Header-Ten-Fixed-Mathlib-Unchanged-Source-Only-Delta-Dec29.tar.xz" "$base/H3-U4-Complete949-R2-Observed-Pruned-Parents738-Historical-Header-Ten-Fixed-Mathlib-Unchanged-Source-Only-Delta-Dec29.tar.xz"
printf '%s  %s\n' "270b1b1162196c5f37705fa457937e22c6ee859ab975d8a41a3bbb4c94f619d2" "$base/H3-U4-Complete949-R2-Observed-Pruned-Parents738-Historical-Header-Ten-Fixed-Mathlib-Unchanged-Source-Only-Delta-Dec29.tar.xz" | sha256sum -c -
python3 - "$H3_COMPLETE949_BASE_SOURCE_DIR" "$base/H3-U4-Complete949-R2-Observed-Pruned-Parents738-Historical-Header-Ten-Fixed-Mathlib-Unchanged-Source-Only-Delta-Dec29.tar.xz" "$base/exact949-source-R2" "$base/ACTUAL-949-R2-OBSERVED-ONLY-SOURCE-MERGE-RECEIPT.json" <<'PY949R2'
import pathlib,sys,tarfile,hashlib,json,shutil
base,delta,out,receipt=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest();b=(base/'SHA256SUMS').read_bytes();assert H(b)=="67c5778c2ad9c9217cb0952f1e6e02f98ea51f82f47011da58146b89c37b1688"
baseRows={n:h for h,n in[l.split('  ',1)for l in b.decode().splitlines()]};assert len(baseRows)==110 and all(H((base/n).read_bytes())==h for n,h in baseRows.items())
assert H(delta.read_bytes())=="270b1b1162196c5f37705fa457937e22c6ee859ab975d8a41a3bbb4c94f619d2" and delta.stat().st_size==16892
with tarfile.open(delta)as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==10 and set(t.getnames())==set(rows)|{'SHA256SUMS'} and not(set(rows)&set(baseRows))
 data={}
 for n,h in rows.items():
  assert pathlib.Path(n).name==n and t.getmember(n).isfile();p=t.extractfile(n).read();assert H(p)==h;data[n]=p
 review=json.loads(data['EXACT-R2-OBSERVED-PARENTS738-ONLY-REPAIR-REVIEW.json']);assert H(data['EXACT-R2-OBSERVED-PARENTS738-ONLY-REPAIR-REVIEW.json'])=="0a95dacf38848aa0a262c0a698e19891b5e54685682710d94914a201e92c6a44" and review['observed_R1_actual_1053_raws_verified'] and review['observed_R1_actual_preproof_KeyError_Parents738'] and not review['observed_R1_lean_started'] and review['actual_old_three_header_Mathlib_required_count_unchanged']==10
 fixture=json.loads(data['ACTUAL-R2-1053-ORIGINAL-RAW-HEADERS-AND-EXACT-TEN-FACET-UNION-FIXTURE-RECEIPT.json']);assert fixture['actual_selected_original_raw_1053_sha_header_pass'] and fixture['actual_prior_pruned_Parents738_raw_not_selected'] and fixture['actual_old_three_module_required_mathlib_header_union_count']==10 and fixture['actual_native_full_physical_standard_facet_check_still_required']
 assert not out.exists();shutil.copytree(base,out)
 for n,p in data.items():(out/n).write_bytes(p)
 allrows=baseRows|rows;ledger=''.join(h+'  '+n+'\n'for n,h in sorted(allrows.items())).encode();assert len(allrows)==120;(out/'SHA256SUMS').write_bytes(ledger);assert all(H((out/n).read_bytes())==h for n,h in allrows.items())
 receipt.write_text(json.dumps({'status':'actual exact 110 base plus 10 observed KeyError-only source patch, no old math or native proof by merge','base_110_source_ledger_sha256':H(b),'r2_patch_archive_sha256':H(delta.read_bytes()),'merged_source_ledger_sha256':H(ledger),'merged_source_member_count':len(allrows),'old_actual_1053_original_SHA_headers_fixture_pass':True,'historical_Parents738_not_selected_and_old_ten_fixed_Mathlib_union_preserved':True},sort_keys=True,indent=2)+'\n')
 print('ACTUAL_949_R2_HEADER_ONLY_PATCH_ALL120_MERGED_SOURCE_SHA',flush=True)
PY949R2
export H3_EXACT949_SOURCE_DIR="$base/exact949-source-R2"
# New R3 source-only shard route, exact old R2 source remains unchanged.
get "$raw/$GITHUB_SHA/$R/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part000" "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part000"
printf '%s  %s\n' "06498cd6a52acae639b47a3a1de26b43f35855d581035c96582f928e6c043e65" "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part000"|sha256sum -c -
test "$(wc -c < "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part000")" = 1000000
get "$raw/$GITHUB_SHA/$R/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part001" "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part001"
printf '%s  %s\n' "328df07c805842fc526d8ac6e6e06e742c2e9fc7445f38967e66b7dd042343db" "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part001"|sha256sum -c -
test "$(wc -c < "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part001")" = 101932
cat "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part000" "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz.part001" > "$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz"
export H3_R3_SOURCE_PACK="$base/H3-U4-949-R3-Actual-R2-Memory-Observed-Exact-SCC-Inventory-And-First-Shard-Only-Source-Dec29.tar.xz"
export H3_R3_SOURCE_SHA='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82'
printf '%s  %s\n' "$H3_R3_SOURCE_SHA" "$H3_R3_SOURCE_PACK"|sha256sum -c -
export H3_R3_SOURCE_DIR="$base/exact949-R3-first-source"
python3 - "$H3_R3_SOURCE_PACK" "$H3_R3_SOURCE_DIR" <<'PY949R3'
import pathlib,tarfile,hashlib,sys
p,o=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest()
assert p.stat().st_size==1101932 and H(p.read_bytes())=='fb85d533c320055c8e9ab76b784d026fefc803d27bb9792f2e4877361eec5a82'
with tarfile.open(p)as z:
 led=z.extractfile('SHA256SUMS').read();assert H(led)=='8a4012d82db08a7e9e303a88512668c79b81565d0a9ced49c274b55adabb7520'
 rows={n:h for h,n in [l.split('  ',1)for l in led.decode().splitlines()]};assert len(rows)==26 and set(z.getnames())==set(rows)|{'SHA256SUMS'}
 o.mkdir(exist_ok=False)
 for n,h in rows.items():
  assert pathlib.Path(n).name==n and z.getmember(n).isfile();b=z.extractfile(n).read();assert H(b)==h;(o/n).write_bytes(b)
 (o/'SHA256SUMS').write_bytes(led)
print('ACTUAL_R3_ALL_NEW_SOURCE_SHA_VERIFIED_NO_PROOF_REPLAY',flush=True)
PY949R3
get "$raw/$GITHUB_SHA/$R/H3-U4-Actual-Shared798-Effective6465-Adjusted013-022-Exact4540-Selective393-RecoveredStock13AuditKThenOther9-SourceOnly-Dec29.tar.xz" "$base/H3-U4-Actual-Shared798-Effective6465-Adjusted013-022-Exact4540-Selective393-RecoveredStock13AuditKThenOther9-SourceOnly-Dec29.tar.xz"
export H3_R3_NEXT_SOURCE_PACK="$base/H3-U4-Actual-Shared798-Effective6465-Adjusted013-022-Exact4540-Selective393-RecoveredStock13AuditKThenOther9-SourceOnly-Dec29.tar.xz"
export H3_R3_NEXT_SOURCE_SHA='ed349d6fb64537eb436c314da8a25f28828c0a78657b9c4efd39d2a1aafa804d'
printf '%s  %s\n' "$H3_R3_NEXT_SOURCE_SHA" "$H3_R3_NEXT_SOURCE_PACK"|sha256sum -c -
export H3_R3_NEXT_SOURCE_DIR="$base/exact949-U4-adjusted013-022-R2-recovered-stock13-source"
python3 - "$H3_R3_NEXT_SOURCE_PACK" "$H3_R3_NEXT_SOURCE_DIR" <<'PY949R4'
import pathlib,tarfile,hashlib,sys
p,o=map(pathlib.Path,sys.argv[1:]);H=lambda b:hashlib.sha256(b).hexdigest()
assert p.stat().st_size==125620 and H(p.read_bytes())=='ed349d6fb64537eb436c314da8a25f28828c0a78657b9c4efd39d2a1aafa804d'
with tarfile.open(p)as z:
 led=z.extractfile('SHA256SUMS').read();assert H(led)=='684292b1e733957afcae1e312903a9806c81de2ea1f83b2cc6eee07c03000901'
 rows={n:h for h,n in[l.split('  ',1)for l in led.decode().splitlines()]};assert len(rows)==66 and set(z.getnames())==set(rows)|{'SHA256SUMS'}
 o.mkdir(exist_ok=False)
 for n,h in rows.items():
  pn=pathlib.Path(n);assert not pn.is_absolute() and '..'not in pn.parts and z.getmember(n).isfile();b=z.extractfile(n).read();assert H(b)==h;target=o/pn;target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
 (o/'SHA256SUMS').write_bytes(led)
print('ACTUAL_U4_ADJUSTED_007_012_ALL60_SOURCE_SHA_NO_PROOF_REPLAY',flush=True)
PY949R4


# Matched original R4T transport-only source pin, then only its physical preparation routine; absolutely no old math launcher.
place_flat() {
 local c="$1" name="$2" sha="$3" d="$4";mkdir "$d"
 get "$raw/$c/$R/$name" "$d.tar.xz"
 printf '%s  %s\n' "$sha" "$d.tar.xz"|sha256sum -c -
 python3 - "$d.tar.xz" "$d" <<'PY'
import sys,hashlib,pathlib,tarfile
q,d=map(pathlib.Path,sys.argv[1:]);assert q.stat().st_size<1024*1024;H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(q)as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert set(t.getnames())==set(rows)|{'SHA256SUMS'}
 for n,h in rows.items():
  m=t.getmember(n);assert m.isfile()and pathlib.Path(n).name==n and m.size<1024*1024;b=t.extractfile(m).read();assert H(b)==h;(d/n).write_bytes(b)
 (d/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PY
 (cd "$d";sha256sum -c --quiet SHA256SUMS)
}
export H3_REVIEWED_DRAFT_DIR="$base/accepted-old-restore-source"
place_flat 255a2d5642ffbb5a3503f452fce20b01606a56b9 H3-Native-Current-LLL-15-Or11-Original-ArbitraryScope-Exact-One-Hydration-Remote-Source-Only-Dec29.tar.xz b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c "$H3_REVIEWED_DRAFT_DIR"
export H3_R4_TRANSPORT_RETRY_DIR="$base/accepted-bounded2-transport-only-source"
place_flat a1db304e319de8c8d81b40ea09aebedcc4396e7e H3-Native-Current-LLL-R4T-Bounded2-Transport-Only-Exact-Corrected-Donor-Source-Only-Dec29.tar.xz c1f932357101c37d1bd4a94119b72b43f941327223aca7aa865494bd6176913a "$H3_R4_TRANSPORT_RETRY_DIR"
export H3_ACTUAL_OUTPUT_DIR="$base/cold-physical-restoration-logs"
printf '%s  %s\n' f3ed85d56c54fab456ed613510ac0cd343d55ffb75558cce30ecfb312e38cfd5 "$H3_R4_TRANSPORT_RETRY_DIR/prepare-exact-native-original-physical-bounded2-only-dec29.sh"|sha256sum -c -
# This file restores exact standard/native physical objects only. Never call its old R4T math wrapper.
# Exact producer transport-only repair: the original pinned copy remains unchanged.
get "$raw/$GITHUB_SHA/$R/prepare-exact-native-original-physical-bounded2-only-no-inherited-empty-dec29.sh" "$base/prepare-exact-no-inherited-empty.sh"
printf '%s  %s\n' '87cfb81ae97c8c9b667cfaeb26358f8b215d57d3ae37c065b94d441e2d7e075a' "$base/prepare-exact-no-inherited-empty.sh"|sha256sum -c -
source "$base/prepare-exact-no-inherited-empty.sh"
P=NativeFiveAfterBothSecondLeavesIntegralWide29Sector40OnExactCurrentDec29
python3 "$draft/restore-actual-both-U2-second-leaves-one-extra-native-root-public-commit-dec29.py" "$work/IW-FA-current-fresh-cold" "$work/BOTH-current-fresh-cold" | tee "$delivery/actual-BOTH-cold14-current.log"
export H3_A9_RAW="$work/BOTH-current-fresh-cold/derived/$P.olean"
printf '%s  %s\n' a9a62031fa01d4f04b2a4d9281c1a49b779fc71fc338ee0d8fcb58e5de2a5491 "$H3_A9_RAW"|sha256sum -c -
test "$(wc -c < "$H3_A9_RAW")" -eq 43896
export H3_VERIFIED_REAL_PROVIDERS="$(cat "$work/BOTH-current-fresh-cold/DERIVED-PATH.txt"):$(realpath "$work/objects"):$(cat "$work/external-first-anchor-path.txt"):$STANDARD_LP"
# Latest already adopted R4T v662. Exactly two public original accepted objects, no regeneration.
R4="$ME/root-approved-current-pending-R4T-example-only"
python3 "$R4/RestoreActualR4TVerifiedOverlayOptional.py" "$base/actual-R4T-overlay" 1fc26ec26886c7e7e3bdaaa604063c9785358175a2e8610ab892d98430f1e498 | tee "$delivery/actual-latest-R4T-two-original-object-restore.log"
export H3_VERIFIED_REAL_PROVIDERS="$base/actual-R4T-overlay:$H3_VERIFIED_REAL_PROVIDERS"
# Latest LLR schema remains original; no manufactured old schema and no old Lean proof.
export H3_ACTUAL_SEPARATE_R4T_PARENT_RECEIPT="$base/actual-R4T-overlay/ACTUAL-FINAL-ACCEPTED-RECEIPT.json"
R4RAW="$base/actual-R4T-overlay/NativeFiveAfterActualOriginalArbitraryScopeSecondLeftOnExactCurrentDec29.olean"
printf '%s  %s\n' '53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c' "$R4RAW" '5681b66fa2ba4fade1de4893f6ac1756180c97b42f1fb567bafeec076936ebc5' "$H3_ACTUAL_SEPARATE_R4T_PARENT_RECEIPT" | sha256sum -c -
get "$raw/$GITHUB_SHA/$R/H3-U4-Exact-Actual-Latest-LLR-Candidate-Schema-And-Closure-Overlay-Readback-Source-Only-Dec29.tar.xz" "$base/actual-new-LLR-hook-source.tar.xz"
printf '%s  %s\n' 'b452b1eea3beb686fa1f58e77270021f9255080002a78cde0f2c77e1a1df76bf' "$base/actual-new-LLR-hook-source.tar.xz"|sha256sum -c -
python3 - "$base" <<'PYLLR'
import pathlib,sys,hashlib,tarfile
p=pathlib.Path(sys.argv[1]);d=p/'actual-new-LLR-hook-source';d.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(p/'actual-new-LLR-hook-source.tar.xz')as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==6 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 for n,h in rows.items():
  assert pathlib.Path(n).name==n and t.getmember(n).isfile();b=t.extractfile(n).read();assert H(b)==h;(d/n).write_bytes(b)
 (d/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PYLLR
LLRSOURCE="$base/actual-new-LLR-hook-source"
export H3_REAL_PRIOR_SPEC="$LLRSOURCE/ROOT-REVIEW-REQUIRED-ACTUAL-LLR-ADOPTED-PARENT-SPEC.json"
export H3_REAL_PRIOR_SPEC_SHA=84690944b35579de744c7272e22785804e336d552588ebb206b25a93483e482f
python3 "$LLRSOURCE/RestoreExactAdoptedLLRParentClosureNoOldProofReplay.py" "$H3_REAL_PRIOR_SPEC" "$H3_REAL_PRIOR_SPEC_SHA" "$work" "$R4RAW" "$H3_A9_RAW" "$base/actual-adopted-LLR-closure" "$LLRSOURCE/RestoreActualReviewedLLRFinalOnlyWithOriginalValidator.py" | tee "$delivery/actual-adopted-LLR-current-seven-raw-only-restore.log"
export H3_REAL_PRIOR_RAW="$base/actual-adopted-LLR-closure/actual-llr-single-final/NativeFiveAfterActualOriginalSecondHighRightSevenThrough184Width3499Dec29.olean"
export H3_REAL_PRIOR_RECEIPT="$base/actual-adopted-LLR-closure/actual-llr-single-final/ACTUAL-FINAL-ACCEPTED-RECEIPT.json"
printf '%s  %s\n' '0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89' "$H3_REAL_PRIOR_RAW" '0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a' "$H3_REAL_PRIOR_RECEIPT" | sha256sum -c -
export H3_VERIFIED_REAL_PROVIDERS="$(cat "$base/actual-adopted-LLR-closure/EXACT-NEW-LLR-PROVIDER-PATHS.txt"):$H3_VERIFIED_REAL_PROVIDERS"

# Only two previously accepted SquarePoly native raws over *actual* LLR cold.
X="$H3_EXACT949_SOURCE_DIR"
printf '%s  %s\n' 'f3a4bad491b52cf9687d41ae7ce7d5c126ccec66b8aa98aab35a295134ce44ac' "$X/restore-actual-native-square-poly-donor-final-over-cold23-dec29.py" '1704ba54361f61f2d0fbdb603e916bacdb21f9e5d95e9ee5943ca7977577065e' "$X/publish-only-actual-native-square-poly-on-LLR-R2-stages-dec29.py" '785fef8131645535a67523edc93d652be5f252f6c324157ff750001f3b84f8da' "$X/EXACT-ACCEPTED-SQUARE-POLY-ON-0bbad-FINAL-RESTORE-SPEC.json"|sha256sum -c -
python3 "$X/restore-actual-native-square-poly-donor-final-over-cold23-dec29.py" "$H3_REAL_PRIOR_RAW" "$X/publish-only-actual-native-square-poly-on-LLR-R2-stages-dec29.py" "$base/actual-adopted-squarepoly-e30a-closure" | tee "$delivery/actual-adopted-squarepoly-e30a-two-raw-only-restore.log"
export H3_REAL_PRIOR_SPEC="$X/EXACT-ACCEPTED-SQUARE-POLY-ON-0bbad-FINAL-RESTORE-SPEC.json"
export H3_REAL_PRIOR_SPEC_SHA=785fef8131645535a67523edc93d652be5f252f6c324157ff750001f3b84f8da
export H3_REAL_PRIOR_RAW="$base/actual-adopted-squarepoly-e30a-closure/derived/NativeFiveAfterActualOriginalSquareAndDedicatedSecondLeftOnActualHighRight184Dec29.olean"
export H3_REAL_PRIOR_RECEIPT="$base/actual-adopted-squarepoly-e30a-closure/ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json"
export H3_VERIFIED_REAL_PROVIDERS="$(cat "$base/actual-adopted-squarepoly-e30a-closure/DERIVED-PATH.txt"):$H3_VERIFIED_REAL_PROVIDERS"
python3 "$X/VerifyExactActualE30aLatestParentEvidenceOnly.py" "$H3_REAL_PRIOR_SPEC" "$H3_REAL_PRIOR_RECEIPT" "$H3_REAL_PRIOR_RAW" "$H3_A9_RAW" "$H3_REAL_PRIOR_SPEC_SHA"
export H3_WATCH="$work/first-input/one-actual-remote-rss-bound.py"
export H3_WATCH_SHA="$(sha256sum "$H3_WATCH"|cut -d' ' -f1)"
# This source is part of a checked immutable first-input archive; verify its own source member from that archive.
(cd "$work/first-input";sha256sum -c --quiet SHA256SUMS)
latest_native_guard
# Only observed preproof defect repaired: Lake may list unbuilt optional Cli.
# Do not create a dummy directory, remove needed module, or weaken original Freeze/CI.
get "$raw/$GITHUB_SHA/$R/NormalizeOnlyVerifiedOptionalAbsentCliSearchPath.py" "$base/normalize-only-known-Cli.py"
printf '%s  %s\n' 'b68f21835c1e28ba05c4312d8d36720a68d9c8172679d816956ed766ec25bd7b' "$base/normalize-only-known-Cli.py"|sha256sum -c -
# Exact standard receipt resides in earlier pinned source-only pack (already SHA-pinned).
# Read the fixed registered facet map for optional Cli absence policy. Actual full native closure comes later.
mkdir "$base/cached-only-exact-prior-std-map"
python3 - "$base" <<'PYSTD'
import sys,urllib.request,json,hashlib,io,tarfile,pathlib,time
d=pathlib.Path(sys.argv[1]);root='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/388b28097f10a2faab97f507d7c50dfc7e4698fe/';p='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/u4-donor731736-latest-selective-pinned-dec29/MANIFEST.json'
def get(path):
 for i in range(3):
  try:
   with urllib.request.urlopen(root+path,timeout=45)as f:return f.read()
  except Exception:
   if i==2:raise
   time.sleep(i+1)
H=lambda b:hashlib.sha256(b).hexdigest()
m=get(p);assert H(m)=='54b1b340cd031daa0c430b8eab8b3e4a18bda2d9113aa5559c8ee6bce8908d67';a=json.loads(m)['archives'][0];parts=[]
for v in a['parts']:
 b=get(v['path']);assert H(b)==v['sha256']and len(b)==v['bytes'];parts.append(b)
b=b''.join(parts);assert H(b)=='8f4a849f9b0e2b6b0e006cc3cec9c33ff1c451ae7b9f77ec14012937793efb45' and len(b)==2300356
with tarfile.open(fileobj=io.BytesIO(b))as z:
 n='original-fixed-runtime-and-4873-standard-attested-facets.json.gz';v=z.extractfile(n).read();assert H(v)=='ca32ee9096511b7c813a5d88635597f5f5c29230a46bbde38abd3a0890cadb52';(d/'cached-only-exact-prior-std-map'/n).write_bytes(v)
PYSTD
fixedStd="$base/cached-only-exact-prior-std-map/original-fixed-runtime-and-4873-standard-attested-facets.json.gz"
H3_VERIFIED_REAL_PROVIDERS="$(python3 "$base/normalize-only-known-Cli.py" "$H3_VERIFIED_REAL_PROVIDERS" "$work/mathlib/.lake/packages/Cli/.lake/build/lib/lean" "$fixedStd" ca32ee9096511b7c813a5d88635597f5f5c29230a46bbde38abd3a0890cadb52 "$base/EXACT-OBSERVED-NORMALIZATION.json")"
export H3_VERIFIED_REAL_PROVIDERS
test -n "$H3_VERIFIED_REAL_PROVIDERS"

# The exact new inner source lives in the immutable 865 packet; generic old core archive
# provides only already-pinned physical transport and independent root raw audit.
inner=PREPARE_TEMPLATE_ACTUAL_ADJUSTED_U4_RANGE_AFTER_SHARED798_NO_PROOF.sh
test ! -e "$ME/$inner";cp "$H3_R3_NEXT_SOURCE_DIR/$inner" "$ME/$inner"
printf '%s  %s\n' '7e5ccfdd2d13c80d10e6b6033ac8b5565613eb3604f36453a74ab59eb3c09979' "$ME/$inner"|sha256sum -c -
export H3_U4_APPROVED_NATIVE_SLOT=reviewed-exact-strongest-U4-original-donor-only-latest-six-LR
export H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK="$base/generic-runner.tar.xz"
export H3_REVIEWED_GENERIC_DONOR_RUNNER_SHA=345daa5652b31df73f1c8cbf6d93c4aad9c241ebdc4bb84f3243c2f65dd8f089
export H3_WORK_NEW="$base/direct-latest-native-U4"
latest_native_guard
bash "$ME/$inner"
# Exact already accepted old parent restore and immutable source recipes, no full duplicate dependencies.
cp "$base/prepare-exact-no-inherited-empty.sh" "$H3_WORK_NEW/logs/actual-corrected-producer-source.sh"
cp "$base/actual-new-LLR-hook-source.tar.xz" "$H3_WORK_NEW/logs/actual-adopted-LLR-hook-source.tar.xz"
cp "$delivery/actual-adopted-LLR-current-seven-raw-only-restore.log" "$H3_WORK_NEW/logs/"
cp "$delivery/actual-adopted-squarepoly-e30a-two-raw-only-restore.log" "$H3_WORK_NEW/logs/"
cp "$base/actual-adopted-squarepoly-e30a-closure/ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json" "$H3_WORK_NEW/logs/"
cp "$base/EXACT-OBSERVED-NORMALIZATION.json" "$H3_WORK_NEW/logs/actual-normalized-only-optional-Cli-search-path.json"
cp "$base/exact865-source-MANIFEST.json" "$H3_WORK_NEW/logs/actual-exact865-source-MANIFEST.json"
cp "$base/ACTUAL-R2-BASE-PLUS-DELTA-MERGE-RECEIPT.json" "$H3_WORK_NEW/logs/ACTUAL-R2-BASE-PLUS-DELTA-MERGE-RECEIPT.json"
cp "$base/ACTUAL-949-BASE-R1-R2-LATEST-DELTA-MERGE-RECEIPT.json" "$H3_WORK_NEW/logs/ACTUAL-949-BASE-R1-R2-LATEST-DELTA-MERGE-RECEIPT.json"
cp "$base/exact949-source-MANIFEST.json" "$H3_WORK_NEW/logs/actual-exact949-source-MANIFEST.json"
cp "$base/generic-MANIFEST.json" "$H3_WORK_NEW/logs/actual-generic-transport-MANIFEST.json"
cp "$base/H3-U4-Complete949-R2-Observed-Pruned-Parents738-Historical-Header-Ten-Fixed-Mathlib-Unchanged-Source-Only-Delta-Dec29.tar.xz" "$H3_WORK_NEW/logs/actual-949-R2-historical-header-only-source-delta.tar.xz"
cp "$base/ACTUAL-949-R2-OBSERVED-ONLY-SOURCE-MERGE-RECEIPT.json" "$H3_WORK_NEW/logs/ACTUAL-949-R2-OBSERVED-ONLY-SOURCE-MERGE-RECEIPT.json"
export H3_VERIFIED_REAL_PROVIDERS="$H3_WORK_NEW/shards:$H3_VERIFIED_REAL_PROVIDERS"
export H3_ACTUAL_ADJUSTED_RANGE_SPEC="$H3_R3_NEXT_SOURCE_DIR/ADJUSTED-RANGE-SPEC.json"
# Only actual first13 recovery job consumes immutable original stock-only raw; future ranges skip.
if test "$(python3 -c 'import json,sys;print(json.load(open(sys.argv[1]))["first_new"])' "$H3_ACTUAL_ADJUSTED_RANGE_SPEC")" = 13;then
 stockMini="$base/recovered-original-stock013-no-K.tar.xz"
 get "$raw/c710966375f2f4303e99c9d484c71a3424247191/$R/Returns/H3-U4-Actual-SCC013-Original-Stock500-Partial-Exact-Raw-And-Logs-No-K-Dec29.tar.xz" "$stockMini"
 printf '%s  %s\n' 'a1d77cd8ddfe45eef393da4fe7b0a163d9b71d8b903ad5b4a74fe9a6b8c0362d' "$stockMini"|sha256sum -c -
 python3 "$H3_R3_NEXT_SOURCE_DIR/RestoreOnlyActualStock013AfterVerifiedPrefix12NoStockReplayDec29.py" "$stockMini" "$H3_WORK_NEW" "$H3_R3_NEXT_SOURCE_DIR" "$H3_ACTUAL_ADJUSTED_RANGE_SPEC"
fi

envfile="$RUNNER_TEMP/h3-u4-adjusted-after-shared798-actual-env.sh"
test ! -e "$envfile"
for var in H3_R3_SOURCE_DIR H3_R3_SOURCE_PACK H3_R3_SOURCE_SHA H3_R3_NEXT_SOURCE_DIR H3_R3_NEXT_SOURCE_PACK H3_R3_NEXT_SOURCE_SHA H3_ACTUAL_ADJUSTED_RANGE_SPEC H3_WORK_NEW H3_VERIFIED_REAL_PROVIDERS LEAN_FIXED_BIN H3_WATCH;do
  test -n "${!var}";printf 'export %s=%q\n' "$var" "${!var}" >> "$envfile"
done
chmod 600 "$envfile"
printf '%s  %s\n' "d4c68460e28dec9f52e530da3a777b13b878bd9dbee79f693207c1ffef5a2c1c" "$H3_R3_NEXT_SOURCE_DIR/RUN_ONE_ACTUAL_ADJUSTED_U4_ORIGINAL_SCC_AFTER_SHARED798_NO_ROOT.sh"|sha256sum -c -
echo 'ACTUAL_HISTORICAL_U4_ADJUSTED_013_022_R2_STOCK013_LOAD_ONLY_READY_NO_OLD_PROOF'

