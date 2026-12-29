#!/usr/bin/env bash
# Exact one-cold source transport and approved current native U4 donor; math step never receives token.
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
  python3 - <<'PY'
import urllib.request,urllib.parse,json
repo='miracleyacchi-lab/open-math-research';branch='research/rect-h3-global-lean-plan-20261219'
def get(u):
 with urllib.request.urlopen(urllib.request.Request(u,headers={'User-Agent':'H3-u4-current-parent-guard'}),timeout=40)as f:return json.load(f)
head=get('https://api.github.com/repos/'+repo+'/git/ref/heads/'+urllib.parse.quote(branch,safe=''))['object']['sha']
m=get('https://raw.githubusercontent.com/'+repo+'/'+head+'/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json')
keys=[k for k,v in m.items() if k.startswith('current_counts_')and isinstance(v,dict)and 'raw'in v]
r=m[max(keys)]
assert int(m['revision'])>=665 and r['raw']=='0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89'and r['whole_inputs_closed']==4 and 'U4'in r['remaining'],('latest current parent changed; prepare latest root, do not run stale',m['revision'],r.get('raw'))
print('PINNED_CURRENT_ACTUAL_LLR_NATIVE_PARENT',head,m['revision'],r['raw'],flush=True)
PY
}
latest_native_guard
base="$RUNNER_TEMP/h3-u4-838-one-phase28-semantic-native-reviews-$GITHUB_RUN_ID";mkdir "$base";cd "$base"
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
# Newly approved strongest donor descriptor ONLY. No strong core replay or earlier root generation.
: "${GITHUB_SHA:?}"
get "$raw/36ab7a6196c3105cbcca13969b1b4522f75642a4/$R/H3-U4-Original816-Only-Eight-New-Raws-Strongest-Exact-Reviewed-Donor-Source-Only-Dec29.tar.xz" "$base/new-donor816-supplement.tar.xz"
printf '%s  %s\n' '93c86771184f028aa82cbb0901aaa1cce39b6311764dfea81f239896b574ea8c' "$base/new-donor816-supplement.tar.xz"|sha256sum -c -
python3 - "$base" <<'PY816'
import sys,tarfile,pathlib,hashlib
d=pathlib.Path(sys.argv[1]);out=d/'actual-approved-new-816-source';out.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(d/'new-donor816-supplement.tar.xz')as t:
 s={n:h for h,n in [l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(s)==30 and set(t.getnames())==set(s)|{'SHA256SUMS'}
 for n,h in s.items():
  p=pathlib.Path(n);assert not p.is_absolute()and '..'not in p.parts and t.getmember(n).isfile()
  b=t.extractfile(n).read();assert H(b)==h;f=out/p;f.parent.mkdir(exist_ok=True,parents=True);f.write_bytes(b)
 (out/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PY816
# Only new 821/828 metadata over existing immutable 816. No earlier proof re-evaluation.
get "$raw/$GITHUB_SHA/$R/H3-U4-Actual-Original821-828-838-Only-FortyTwo-New-Raws-Reviewed-Donor-Supplement-Source-Only-Dec29.tar.xz" "$base/new-donor838-supplement.tar.xz"
printf '%s  %s\n' '99568c19ceb21f01b903af66e61206c8f7c4318dfa065b16b9413561bb28206d' "$base/new-donor838-supplement.tar.xz"|sha256sum -c -
python3 - "$base" <<'PY838'
import sys,tarfile,pathlib,hashlib
d=pathlib.Path(sys.argv[1]);out=d/'actual-approved-new-816-source';H=lambda b:hashlib.sha256(b).hexdigest();assert out.is_dir()
with tarfile.open(d/'new-donor838-supplement.tar.xz')as t:
 s={n:h for h,n in [l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(s)==34 and set(t.getnames())==set(s)|{'SHA256SUMS'}
 for n,h in s.items():
  p=pathlib.Path(n);assert p.name==n and t.getmember(n).isfile();b=t.extractfile(n).read();assert H(b)==h
  f=out/('README-original-821.ja.txt' if n=='README.ja.txt' else n);assert not f.exists(),('unexpected metadata overwrite',str(f));f.write_bytes(b)
 (out/'SHA256SUMS-821-828-838').write_bytes(t.extractfile('SHA256SUMS').read())
PY838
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
# Append separately reviewed non-proof validator and wrapper without changing the accepted generic archive.
for item in VerifyActualNativeCurrentLLRParentEvidenceOnly.py RUN_ONLY_APPROVED_STRONGEST_DONOR_CURRENT_NATIVE_U4_ACTUAL_LLR_SCHEMA_NO_TRIGGER.sh; do test ! -e "$ME/$item";cp "$LLRSOURCE/$item" "$ME/$item";done
printf '%s  %s\n' '8d59ba215aa50c4ec229fa11d6512663e75b241a3a37c8649753b0494c409994' "$ME/VerifyActualNativeCurrentLLRParentEvidenceOnly.py" '88a7fe02c4857925273cc740edf7fa1bd18223bae1286f418f39c5f2101aab42' "$ME/RUN_ONLY_APPROVED_STRONGEST_DONOR_CURRENT_NATIVE_U4_ACTUAL_LLR_SCHEMA_NO_TRIGGER.sh"|sha256sum -c -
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
# No root/provider definition has been changed. Original required 124/actual module/full facet checks unchanged.
# New exact one-theorem-reviewed semantic packet. Both previously accepted generic audit and all
# physical original closure/facet gates unchanged. No other same-name collision substitution.
get "$raw/$GITHUB_SHA/$R/u4-one-phase28-semantic-theorem-exact-core-only-dec29/MANIFEST.json" "$base/semantic-phase28-MANIFEST.json"
printf '%s  %s\n' '7f8d83a1b085a78c61de0dcb672fd18ecef435e72332a4adb344e1ce25e7df46' "$base/semantic-phase28-MANIFEST.json"|sha256sum -c -
python3 - "$base" "$GITHUB_SHA" <<'PYSEM'
import sys,pathlib,hashlib,json,tarfile,io,urllib.request,time
b=pathlib.Path(sys.argv[1]);c=sys.argv[2];H=lambda x:hashlib.sha256(x).hexdigest();q=json.load(open(b/'semantic-phase28-MANIFEST.json'));parts=[]
assert q['archive_sha256']=='704c8f5f7c61ad3d5c27e25ef7d8917f8f44ff7f21e1e06ea9cfff42f2963c1d' and q['archive_bytes']==783120 and q['inner_count']==24 and len(q['parts'])==12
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
a=b''.join(parts);assert len(a)==783120 and H(a)=='704c8f5f7c61ad3d5c27e25ef7d8917f8f44ff7f21e1e06ea9cfff42f2963c1d';(b/'actual-one-phase28-semantic-core.tar.xz').write_bytes(a);d=b/'actual-one-phase28-semantic-core';d.mkdir()
with tarfile.open(fileobj=io.BytesIO(a))as t:
 rows={n:h for h,n in[l.split('  ',1)for l in t.extractfile('SHA256SUMS').read().decode().splitlines()]};assert len(rows)==24 and set(t.getnames())==set(rows)|{'SHA256SUMS'}
 for n,h in rows.items():
  p=pathlib.Path(n);assert p.name==n and t.getmember(n).isfile();v=t.extractfile(n).read();assert H(v)==h;(d/n).write_bytes(v)
 (d/'SHA256SUMS').write_bytes(t.extractfile('SHA256SUMS').read())
PYSEM
export H3_ONE_PHASE28_SEMANTIC_CORE_SOURCE_DIR="$base/actual-one-phase28-semantic-core"
export H3_ONE_PHASE28_SEMANTIC_CORE_PACK="$base/actual-one-phase28-semantic-core.tar.xz"
get "$raw/$GITHUB_SHA/$R/RUN_ONLY_APPROVED_STRONGEST_DONOR_ACTUAL_LLR_ONE_PHASE28_SEMANTIC_THEOREM_NO_TRIGGER.sh" "$ME/RUN_ONLY_APPROVED_STRONGEST_DONOR_ACTUAL_LLR_ONE_PHASE28_SEMANTIC_THEOREM_NO_TRIGGER.sh"
printf '%s  %s\n' '954e8d904486397426791de945fd75053c670d73294f6fe3b289381f8e14f610' "$ME/RUN_ONLY_APPROVED_STRONGEST_DONOR_ACTUAL_LLR_ONE_PHASE28_SEMANTIC_THEOREM_NO_TRIGGER.sh"|sha256sum -c -
export H3_U4_APPROVED_NATIVE_SLOT=reviewed-exact-strongest-U4-original-donor-only-latest-six-LR
export H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK="$base/generic-runner.tar.xz"
export H3_REVIEWED_GENERIC_DONOR_RUNNER_SHA=345daa5652b31df73f1c8cbf6d93c4aad9c241ebdc4bb84f3243c2f65dd8f089
export H3_APPROVED_DONOR_SOURCE_DIR="$base/actual-approved-new-816-source"
export H3_APPROVED_RAW_CHAIN_SPEC="$H3_APPROVED_DONOR_SOURCE_DIR/ROOT-REVIEW-REQUIRED-DONOR-CHAIN-838.json"
export H3_APPROVED_RAW_CHAIN_SPEC_SHA=0753f7e0a04542b1b5b339b47634aa678afc248453ba4c2e29d3cab98a1147fe
export H3_APPROVED_FINAL_DONOR_SPEC="$H3_APPROVED_DONOR_SOURCE_DIR/ROOT-REVIEW-REQUIRED-APPROVED-CANDIDATE-838-EXTERNAL-ORIGINAL.json"
export H3_APPROVED_FINAL_DONOR_SPEC_SHA=d8b9742a676d63f2fd5598fb030123040a6769b2af331169cb70255c9ef1e406
export H3_WORK_NEW="$base/direct-latest-native-U4"
bash "$ME/RUN_ONLY_APPROVED_STRONGEST_DONOR_ACTUAL_LLR_ONE_PHASE28_SEMANTIC_THEOREM_NO_TRIGGER.sh"
# Supplement custody and exact observed search normalization are part of early accepted result.
cp "$base/new-donor816-supplement.tar.xz" "$H3_WORK_NEW/logs/actual-approved-new-816-source-supplement.tar.xz"
cp "$base/new-donor838-supplement.tar.xz" "$H3_WORK_NEW/logs/actual-approved-new-838-source-supplement.tar.xz"
cp "$base/prepare-exact-no-inherited-empty.sh" "$H3_WORK_NEW/logs/actual-corrected-producer-source.sh"
cp "$base/actual-new-LLR-hook-source.tar.xz" "$H3_WORK_NEW/logs/actual-adopted-LLR-hook-source.tar.xz"
cp "$delivery/actual-adopted-LLR-current-seven-raw-only-restore.log" "$H3_WORK_NEW/logs/"
cp "$base/EXACT-OBSERVED-NORMALIZATION.json" "$H3_WORK_NEW/logs/actual-normalized-only-optional-Cli-search-path.json"
# Save exact current raw/audited/K result immediately; no further Lean stages before artifact.
python3 "$ME/EARLY_ActualCandidateReturnForSeparatePublisher_NoGit.py" "$H3_WORK_NEW" "$H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK" "$RUNNER_TEMP/h3-u4-native838-phase28-actual-early-return"
