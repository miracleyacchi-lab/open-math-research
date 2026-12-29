#!/usr/bin/env bash
# Source-only template. Fill one immutable R2 source commit after parent grants ref.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = u2-v24-true-p-bridge-r2-cwd
printf '%s  %s\n' "$CAPSULE_SHA" "$(realpath "$0")" | sha256sum -c -
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
W="$(mktemp -d "$RUNNER_TEMP/h3-true-P-73-r2-bridge.XXXXXXXX")"
place() {
 local commit="$1" name="$2" sha="$3" sz="$4" cnt="$5" dest="$6"
 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "$raw/$commit/$root/$name" -o "$dest.tar.xz"
 printf '%s  %s\n' "$sha" "$dest.tar.xz" | sha256sum -c -
 test "$(wc -c < "$dest.tar.xz")" = "$sz"
 python3 - "$dest.tar.xz" "$dest" "$cnt" <<'PY'
import pathlib,tarfile,hashlib,sys
P,D=map(pathlib.Path,sys.argv[1:3]);D.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(P,'r:xz')as t:
 n=t.getnames();assert len(n)==int(sys.argv[3]) and len(set(n))==len(n)
 for m in t.getmembers():
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<1000000
  (D/m.name).write_bytes(t.extractfile(m).read())
 s={n:h for h,n in (l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
 assert set(s)|{'SHA256SUMS'}==set(n) and all(H((D/n).read_bytes())==h for n,h in s.items())
PY
}
export H3_REVIEWED_DRAFT_DIR="$W/source-original"
export H3_R2_SOURCE_DIR="$W/source-r2"
place 166646a73984319e7eb2c1b8d6b25bf0cddb56db H3-U2-V24-713-Actual683-Exact73-Only-Original-Movement-Lambda-Stock3326-Source-Only-Dec29.tar.xz 9f9cda14c1d392ae171ff9c12c6c2bb6d61c644c2842ea746ec270ddb0248766 57076 36 "$H3_REVIEWED_DRAFT_DIR"
place 29e63b2997b9aeee69b1fa8b74fe43e8c24c002a H3-U2-V24-713-True-P-Ordinary-Movement-Bridge-R2-Observed-Cwd-Only-Actual73-Load-Only-Source-Dec29.tar.xz a858ecdf80dd25a5fa2bc4ad593defb45b5daa2521792f13a8f1bc0309538712 6944 7 "$H3_R2_SOURCE_DIR"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/true-P-exact73-bridge-r2-new-accepted"
collect() {
 set +e
 python3 - "$H3_ACTUAL_OUTPUT_DIR" <<'PY'
from pathlib import Path
import sys,base64,hashlib,json,tarfile,io
D=Path(sys.argv[1]);s='bridge';p=D/('H3-U2-V24-713-True-P-Actual683-'+s+'-exact-actual-Dec29.tar.xz')
if not p.exists():sys.exit(0)
b=p.read_bytes();H=lambda a:hashlib.sha256(a).hexdigest()
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 d={n:t.extractfile(n).read()for n in t.getnames()};ls={n:h for h,n in(l.split('  ',1)for l in d['SHA256SUMS'].decode().splitlines())}
 assert set(ls)|{'SHA256SUMS'}==set(d) and all(H(d[n])==h for n,h in ls.items())
 rec=json.loads(d['ACTUAL-accepted-'+s+'.json']);assert rec['phase']==s and rec['standard_axioms_only'] and not rec['prior_math_replayed'] and not rec['official_root_changed']
 assert rec['raw_sha256']==H(d[rec['module']+'.olean'])
a=base64.b64encode(b).decode();print('ACTUAL_TRUE_P_STAGE_ARCHIVE',s,p.name,len(b),H(b),len(d),flush=True)
for i in range(0,len(a),1536):print('ACTUAL_TRUE_P_ARCHIVE_CHUNK',s,i//1536,a[i:i+1536],flush=True)
print('ACTUAL_TRUE_P_STAGE_END',s,len(a),flush=True)
PY
}
trap collect EXIT
bash "$H3_R2_SOURCE_DIR/run-only-new-true-P-73-ordinary-bridge-r2-observed-cwd-path-dec29.sh"
