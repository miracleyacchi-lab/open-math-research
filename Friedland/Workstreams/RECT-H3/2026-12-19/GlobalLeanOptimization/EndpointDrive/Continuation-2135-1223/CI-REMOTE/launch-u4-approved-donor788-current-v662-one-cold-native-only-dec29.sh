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
assert int(m['revision'])>=662 and r['raw']=='53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c'and r['whole_inputs_closed']==4 and 'U4'in r['remaining'],('latest current parent changed; prepare latest root, do not run stale',m['revision'],r.get('raw'))
print('PINNED_CURRENT_R4T_NATIVE_PARENT',head,m['revision'],r['raw'],flush=True)
PY
}
latest_native_guard
base="$RUNNER_TEMP/h3-u4-788-reviews-$GITHUB_RUN_ID";mkdir "$base";cd "$base"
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
source "$H3_R4_TRANSPORT_RETRY_DIR/prepare-exact-native-original-physical-bounded2-only-dec29.sh"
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
export H3_REAL_PRIOR_RAW="$base/actual-R4T-overlay/NativeFiveAfterActualOriginalArbitraryScopeSecondLeftOnExactCurrentDec29.olean"
export H3_REAL_PRIOR_RECEIPT="$base/actual-R4T-overlay/ACTUAL-FINAL-ACCEPTED-RECEIPT.json"
export H3_REAL_PRIOR_SPEC="$R4/ROOT-REVIEW-REQUIRED-R4T-ACTUAL-PARENT-SPEC.json"
export H3_REAL_PRIOR_SPEC_SHA=bcb576fc2e0a4a22b4f89da92a5da66f2fa873581c27de8418b3d1a4b6aca092
printf '%s  %s\n' 53207f2e1baa21ff297499fdcdddef474de0a32fc0a913c925a521a683c5022c "$H3_REAL_PRIOR_RAW" 5681b66fa2ba4fade1de4893f6ac1756180c97b42f1fb567bafeec076936ebc5 "$H3_REAL_PRIOR_RECEIPT"|sha256sum -c -
export H3_WATCH="$work/first-input/one-actual-remote-rss-bound.py"
export H3_WATCH_SHA="$(sha256sum "$H3_WATCH"|cut -d' ' -f1)"
# This source is part of a checked immutable first-input archive; verify its own source member from that archive.
(cd "$work/first-input";sha256sum -c --quiet SHA256SUMS)
latest_native_guard
export H3_U4_APPROVED_NATIVE_SLOT=reviewed-exact-strongest-U4-original-donor-only-latest-six-LR
export H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK="$base/generic-runner.tar.xz"
export H3_REVIEWED_GENERIC_DONOR_RUNNER_SHA=345daa5652b31df73f1c8cbf6d93c4aad9c241ebdc4bb84f3243c2f65dd8f089
export H3_APPROVED_DONOR_SOURCE_DIR="$ME/approved-evidence-source-788"
export H3_APPROVED_RAW_CHAIN_SPEC="$H3_APPROVED_DONOR_SOURCE_DIR/ROOT-REVIEW-REQUIRED-DONOR-CHAIN-788.json"
export H3_APPROVED_RAW_CHAIN_SPEC_SHA=ff276cae7e0342ab4ee658bb565b453a12d5c0aac1cf851140a8df4e4967bbe4
export H3_APPROVED_FINAL_DONOR_SPEC="$H3_APPROVED_DONOR_SOURCE_DIR/ROOT-REVIEW-REQUIRED-APPROVED-CANDIDATE-788-EXTERNAL-ORIGINAL.json"
export H3_APPROVED_FINAL_DONOR_SPEC_SHA=fb075f92873a7fd84d5d2f4958d5e26ead2aeb1887e104addf14cee636d71089
export H3_WORK_NEW="$base/direct-latest-native-U4"
bash "$ME/RUN_ONLY_APPROVED_STRONGEST_DONOR_CURRENT_NATIVE_U4_NO_TRIGGER.sh"
# Save exact current raw/audited/K result immediately; no further Lean stages before artifact.
python3 "$ME/EARLY_ActualCandidateReturnForSeparatePublisher_NoGit.py" "$H3_WORK_NEW" "$H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK" "$RUNNER_TEMP/h3-u4-native788-actual-early-return"
