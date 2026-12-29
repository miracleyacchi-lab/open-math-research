#!/usr/bin/env bash
# TEMPLATE: root must pin the exact reviewed source archive commit and sha.
# Only donor A/B/C. Dynamic LLR-only official graft separate after actual proof.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = 'u2-native-llr-low-d-7-184-r2-receipt'
SOURCE_COMMIT='0f1918bb7824f6c4f69cb15d7d899a5e5a696b48'
SOURCE_SHA='b88c2012f311611d39a9638b0de50386b3e0209e391d22b4d03fc8cbdada5027'
SOURCE_PATH='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-U2-Native-High-Right-Low-Defect-2-4-Width3499-Pivot184-R2-Only-Observed-Receipt-FQN-Source-Only-Dec29.tar.xz'
[[ "$SOURCE_COMMIT" =~ ^[0-9a-f]{40}$ && "$SOURCE_SHA" =~ ^[0-9a-f]{64}$ ]]
sourcePack="$RUNNER_TEMP/actual-native-LLR-low-d-source.tar.xz"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$SOURCE_COMMIT/$SOURCE_PATH" -o "$sourcePack"
printf '%s  %s\n' "$SOURCE_SHA" "$sourcePack" | sha256sum -c -
export H3_LOW_D_SOURCE_DIR="$RUNNER_TEMP/actual-native-LLR-low-d-source"
export H3_REVIEWED_DRAFT_DIR="$RUNNER_TEMP/actual-native-old-exact-hydration-source"
mkdir "$H3_LOW_D_SOURCE_DIR" "$H3_REVIEWED_DRAFT_DIR"
python3 - "$sourcePack" "$H3_LOW_D_SOURCE_DIR" "$H3_REVIEWED_DRAFT_DIR" <<'PY'
import tarfile,sys,pathlib,hashlib
p,d,old=map(pathlib.Path,sys.argv[1:]);assert p.stat().st_size<2*1024*1024
H=lambda x:hashlib.file_digest(x.open('rb'),'sha256').hexdigest()
def unpack(p,d):
 with tarfile.open(p,'r:xz')as t:
  seen=set()
  for e in t:
   q=pathlib.PurePosixPath(e.name)
   assert e.isfile() and not q.is_absolute() and '..' not in q.parts and e.name not in seen and e.size<2*1024*1024
   seen.add(e.name);z=d/e.name;z.parent.mkdir(exist_ok=True,parents=True)
   with z.open('xb')as o:o.write(t.extractfile(e).read())
 q={k:v for v,k in(l.split('  ',1)for l in(d/'SHA256SUMS').read_text().splitlines())};assert set(q)|{'SHA256SUMS'}==seen
 assert all(H(d/n)==s for n,s in q.items())
unpack(p,d)
oldpack=d/'old-exact-native-hydration-source-pack.tar.xz'
assert H(oldpack)=='b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c'
unpack(oldpack,old)
PY
(cd "$H3_LOW_D_SOURCE_DIR";sha256sum -c SHA256SUMS)
(cd "$H3_REVIEWED_DRAFT_DIR";sha256sum -c SHA256SUMS)
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/actual-native-high-right-low-d-7-184-output-$GITHUB_RUN_ID"
bash "$H3_LOW_D_SOURCE_DIR/run-native-low-d-combined-7-184-one-hydration-dec29.sh"
