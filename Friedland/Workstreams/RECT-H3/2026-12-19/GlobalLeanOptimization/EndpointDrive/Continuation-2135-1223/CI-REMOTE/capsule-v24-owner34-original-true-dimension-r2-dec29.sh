#!/usr/bin/env bash
# Read-only fixed original source; parent controls activation separately.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
test "$CAPSULE_ID" = u2-v24-owner34-original-true-dimension-r2
printf '%s  %s\n' "$CAPSULE_SHA" "$(realpath "$0")" | sha256sum -c -
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
W="$(mktemp -d "$RUNNER_TEMP/h3-owner34-source.XXXXXXXX")"
ROOT='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
PREFIX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
# The parent activation pins this exact immutable launcher commit. The
# identical source archive is co-pinned at that same commit; strict hash and
# byte size checks below reject any mismatch without traversing branch HEAD.
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ ]]
test "$CAPSULE_PATH" = "${PREFIX}capsule-v24-owner34-original-true-dimension-r2-dec29.sh"
NEWG='f3b1bab4e5a1d14dfc6e95eecafccab42f36039b'
OLDG='166646a73984319e7eb2c1b8d6b25bf0cddb56db'
NEWP='H3-U2-V24-712-Original-True-Owner-Dimension-Upper-And-Old-Seam-Lower34-On-Actual73-71-61-Source-Only-Dec29.tar.xz'
OLDP='H3-U2-V24-713-Actual683-Exact73-Only-Original-Movement-Lambda-Stock3326-Source-Only-Dec29.tar.xz'
get(){ curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "$ROOT/$1/$PREFIX$2" -o "$3"; }
get "$NEWG" "$NEWP.part000" "$W/new.part000"
printf '%s  %s\n' cde9f1a81be9482f38823c559bd5ebc9b6ef090c9f4c47314db52efa1f0870cc "$W/new.part000" | sha256sum -c -
test "$(wc -c < "$W/new.part000")" = 120000
get "$NEWG" "$NEWP.part001" "$W/new.part001"
printf '%s  %s\n' abc66ac69b3a9c88e2862e96e00f01a00f2ee3f7131f3a3f61bffa71b8506d3b "$W/new.part001" | sha256sum -c -
test "$(wc -c < "$W/new.part001")" = 120000
get "$NEWG" "$NEWP.part002" "$W/new.part002"
printf '%s  %s\n' 9d370f9cea48c24d5e9063aa93969273dda8c87b2a81e1d354ccd059c4a65db4 "$W/new.part002" | sha256sum -c -
test "$(wc -c < "$W/new.part002")" = 72076
cat "$W/new.part000" "$W/new.part001" "$W/new.part002" > "$W/new.tar.xz"
get "$OLDG" "$OLDP" "$W/old.tar.xz"
printf '%s  %s\n' 610e73a5c692de628ee0624c6ea6fc17054352521717431358ab41389a99b8ac "$W/new.tar.xz" | sha256sum -c -
printf '%s  %s\n' 9f9cda14c1d392ae171ff9c12c6c2bb6d61c644c2842ea746ec270ddb0248766 "$W/old.tar.xz" | sha256sum -c -
test "$(wc -c < "$W/new.tar.xz")" = 312076
test "$(wc -c < "$W/old.tar.xz")" = 57076
python3 - "$W" <<'PY'
import pathlib,tarfile,hashlib,sys
W=pathlib.Path(sys.argv[1]);H=lambda b:hashlib.sha256(b).hexdigest()
for phase,count in [('new',31),('old',36)]:
 D=W/phase;D.mkdir()
 with tarfile.open(W/(phase+'.tar.xz'),'r:xz')as t:
  n=t.getnames();assert len(n)==count and len(set(n))==count
  for m in t.getmembers():
   assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<1000000
   (D/m.name).write_bytes(t.extractfile(m).read())
  s={n:h for h,n in(l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
  assert set(s)|{'SHA256SUMS'}==set(n) and all(H((D/n).read_bytes())==h for n,h in s.items())
PY
get "$CAPSULE_COMMIT" 'H3-U2-V24-712-Owner34-R2-Exact-One-Observed-Original-Provider-Row-Correction-Source-Only-Dec29.tar.xz' "$W/r2.tar.xz"
printf '%s  %s\n' '25eb6329b44cfec8d434e84992d564ed0894f1708a75a212df2cc34e200081d4' "$W/r2.tar.xz" | sha256sum -c -
test "$(wc -c < "$W/r2.tar.xz")" = 10256
python3 - "$W" <<'PYR2'
import pathlib,tarfile,hashlib,sys
W=pathlib.Path(sys.argv[1]);D=W/'r2';D.mkdir();H=lambda b:hashlib.sha256(b).hexdigest()
with tarfile.open(W/'r2.tar.xz','r:xz')as t:
 n=t.getnames();assert len(n)==6==len(set(n))
 for m in t.getmembers():
  assert m.isfile() and pathlib.Path(m.name).name==m.name and m.size<1000000
  (D/m.name).write_bytes(t.extractfile(m).read())
 s={n:h for h,n in(l.split('  ',1)for l in(D/'SHA256SUMS').read_text().splitlines())}
 assert set(n)==set(s)|{'SHA256SUMS'} and all(H((D/k).read_bytes())==h for k,h in s.items())
PYR2
python3 "$W/r2/apply-only-observed-owner34-provider-row-dec29.py" "$W/new" "$W/r2"
export H3_REVIEWED_DRAFT_DIR="$W/new" H3_OLD_SOURCE_DIR="$W/old"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/owner34-new-accepted"
collect(){
 set +e
 python3 - "$H3_ACTUAL_OUTPUT_DIR" <<'PY'
from pathlib import Path
import sys,base64,hashlib,json,tarfile,io
D=Path(sys.argv[1]);p=D/'H3-U2-V24-712-Original-True-Owner-Dimension-Upper-And-Old-Seam-Lower34-On-Actual73-71-61-Actual-Dec29.tar.xz'
if not p.is_file():sys.exit(0)
b=p.read_bytes();H=lambda x:hashlib.sha256(x).hexdigest()
with tarfile.open(fileobj=io.BytesIO(b),mode='r:xz')as t:
 d={n:t.extractfile(n).read()for n in t.getnames()};s={n:h for h,n in(l.split('  ',1)for l in d['SHA256SUMS'].decode().splitlines())};assert set(s)|{'SHA256SUMS'}==set(d) and all(H(d[n])==h for n,h in s.items())
 r=json.loads(d['ACTUAL-accepted-owner34.json']);assert r['new_original_selected']==34 and r['old_actual_exact_base_compare']==5 and r['same_prop_variants']==0 and r['standard_axioms_only'] and not r['prior_math_replayed'] and not r['official_root_changed'];assert r['raw_sha256']==H(d[r['module']+'.olean'])
print('OWNER34_ACTUAL_STAGE_ARCHIVE',p.name,len(b),H(b),len(d),flush=True)
a=base64.b64encode(b).decode()
for i in range(0,len(a),1536):print('OWNER34_ACTUAL_ARCHIVE_CHUNK',i//1536,a[i:i+1536],flush=True)
print('OWNER34_ACTUAL_STAGE_END',len(a),flush=True)
PY
}
trap collect EXIT
bash "$H3_REVIEWED_DRAFT_DIR/run-only-new-owner34-on-actual73-71-61-readonly-dec29.sh"
