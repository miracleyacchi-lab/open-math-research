#!/usr/bin/env bash
# TEMPLATE: root must pin actual reviewed source pack and publish separately.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = 'u2-native-lll-original-arbitrary-scope'
SOURCE_COMMIT='255a2d5642ffbb5a3503f452fce20b01606a56b9'
SOURCE_SHA='b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c'
SOURCE_PATH='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/H3-Native-Current-LLL-15-Or11-Original-ArbitraryScope-Exact-One-Hydration-Remote-Source-Only-Dec29.tar.xz'
[[ "$SOURCE_COMMIT" =~ ^[0-9a-f]{40}$ && "$SOURCE_SHA" =~ ^[0-9a-f]{64}$ ]]
sourcePack="$RUNNER_TEMP/actual-native-lll-original-arbitrary-scope-reviewed-source.tar.xz"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$SOURCE_COMMIT/$SOURCE_PATH" -o "$sourcePack"
printf '%s  %s\n' "$SOURCE_SHA" "$sourcePack" | sha256sum -c -
export H3_REVIEWED_DRAFT_DIR="$RUNNER_TEMP/actual-native-lll-original-arbitrary-scope-reviewed-source"
mkdir "$H3_REVIEWED_DRAFT_DIR"
python3 - "$sourcePack" "$H3_REVIEWED_DRAFT_DIR" <<'PY'
import tarfile,sys,pathlib,hashlib
p,d=map(pathlib.Path,sys.argv[1:]);assert p.stat().st_size<1024*1024
with tarfile.open(p,'r:xz')as t:
 seen=set()
 for e in t:
  assert e.isfile() and pathlib.Path(e.name).name==e.name and e.name not in seen and e.size<1024*1024
  seen.add(e.name);(d/e.name).write_bytes(t.extractfile(e).read())
q={k:v for v,k in(l.split('  ',1)for l in(d/'SHA256SUMS').read_text().splitlines())};assert set(q)|{'SHA256SUMS'}==seen
assert all(hashlib.file_digest((d/n).open('rb'),'sha256').hexdigest()==s for n,s in q.items())
PY
(cd "$H3_REVIEWED_DRAFT_DIR";sha256sum -c SHA256SUMS)
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/actual-native-lll-proof-output-$GITHUB_RUN_ID"
bash "$H3_REVIEWED_DRAFT_DIR/run-native-LLL-15-or11-original-proof-consumption-one-hydration-dec29.sh"
