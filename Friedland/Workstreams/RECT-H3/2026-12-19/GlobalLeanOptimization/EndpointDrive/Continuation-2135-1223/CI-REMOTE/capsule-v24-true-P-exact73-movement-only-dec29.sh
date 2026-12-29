#!/usr/bin/env bash
# Bound read-only exact source. Parent controls activation separately.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = u2-v24-true-p-exact73-movement
printf '%s  %s\n' "$CAPSULE_SHA" "$(realpath "$0")" | sha256sum -c -
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
W="$(mktemp -d "$RUNNER_TEMP/h3-true-P-73-source.XXXXXXXX")"
G=166646a73984319e7eb2c1b8d6b25bf0cddb56db
P='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-V24-713-Actual683-Exact73-Only-Original-Movement-Lambda-Stock3326-Source-Only-Dec29.tar.xz'
S=9f9cda14c1d392ae171ff9c12c6c2bb6d61c644c2842ea746ec270ddb0248766
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$G/$P" -o "$W/source.tar.xz"
printf '%s  %s\n' "$S" "$W/source.tar.xz" | sha256sum -c -
test "$(wc -c < "$W/source.tar.xz")" = 57076
python3 - "$W/source.tar.xz" "$W/src" <<'PY'
import pathlib,tarfile,hashlib,sys
P,D=map(pathlib.Path,sys.argv[1:]);D.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(P,'r:xz')as t:
 n=t.getnames();assert len(n)==36 and len(set(n))==36
 for m in t.getmembers():
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<1000000
  (D/m.name).write_bytes(t.extractfile(m).read())
 s={n:h for h,n in (l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
 assert set(s)|{'SHA256SUMS'}==set(n) and all(H((D/n).read_bytes())==h for n,h in s.items())
PY
export H3_REVIEWED_DRAFT_DIR="$W/src"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/true-P-exact73-new-accepted"
# Emit only accepted phase archives, preserving a successful selected phase
# even if subsequent ordinary source fails. No root or repository writes.
collect() {
 set +e
 python3 - "$H3_ACTUAL_OUTPUT_DIR" <<'PY'
from pathlib import Path
import sys,base64,hashlib,json,tarfile,io
D=Path(sys.argv[1])
if not D.exists():sys.exit(0)
for s in ('selected','bridge'):
 p=D/('H3-U2-V24-713-True-P-Actual683-'+s+'-exact-actual-Dec29.tar.xz')
 if not p.exists():continue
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
bash "$H3_REVIEWED_DRAFT_DIR/run-only-new-actual-true-P-73-selector-and-normal-movement-dec29.sh"
