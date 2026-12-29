#!/usr/bin/env bash
# TEMPLATE: original exact R4 source already pinned; new transport-only pack commit/sha to be inserted by root.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}"
test "$CAPSULE_ID" = u2-native-lll-r4-bounded2-transport-donor-final
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
SOURCE_COMMIT='adae1661f87028ba6c4551285579093ff6c87c7d'
SOURCE_SHA='f7e574f56d0a98b6922a0a096a722e87a09d72c033ee7f7f5835382d17cc0fd2'
[[ "$SOURCE_COMMIT" =~ ^[0-9a-f]{40}$ && "$SOURCE_SHA" =~ ^[0-9a-f]{64}$ ]]
place() {
 local commit="$1" path="$2" sha="$3" d="$4"
 mkdir "$d"
 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "$raw/$commit/$root/$path" -o "$d.tar.xz"
 printf '%s  %s\n' "$sha" "$d.tar.xz" | sha256sum -c -
 python3 - "$d.tar.xz" "$d" <<'PYPLACE'
import tarfile,sys,pathlib,hashlib
p,d=map(pathlib.Path,sys.argv[1:]);assert p.stat().st_size<1024*1024
with tarfile.open(p,'r:xz')as t:
 seen=set()
 for e in t:
  assert e.isfile() and pathlib.Path(e.name).name==e.name and e.name not in seen and e.size<1024*1024
  seen.add(e.name);(d/e.name).write_bytes(t.extractfile(e).read())
q={k:v for v,k in(l.split('  ',1)for l in(d/'SHA256SUMS').read_text().splitlines())};assert set(q)|{'SHA256SUMS'}==seen
assert all(hashlib.file_digest((d/n).open('rb'),'sha256').hexdigest()==s for n,s in q.items())
PYPLACE
 (cd "$d";sha256sum -c SHA256SUMS)
}
export H3_REVIEWED_DRAFT_DIR="$RUNNER_TEMP/actual-native-lll-pinned-older-source"
place 255a2d5642ffbb5a3503f452fce20b01606a56b9 H3-Native-Current-LLL-15-Or11-Original-ArbitraryScope-Exact-One-Hydration-Remote-Source-Only-Dec29.tar.xz b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c "$H3_REVIEWED_DRAFT_DIR"
export H3_R4_SOURCE_DIR="$RUNNER_TEMP/actual-native-lll-r4-donor-final-only-source"
place "$SOURCE_COMMIT" H3-Native-Current-LLL-R4-Alpha6-And-ImplicitAxes2-Only-New-Donor-Final-Source-Only-Dec29.tar.xz "$SOURCE_SHA" "$H3_R4_SOURCE_DIR"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/actual-native-lll-r4-proof-output-$GITHUB_RUN_ID"
TRANSPORT_COMMIT='a1db304e319de8c8d81b40ea09aebedcc4396e7e'
TRANSPORT_SHA='c1f932357101c37d1bd4a94119b72b43f941327223aca7aa865494bd6176913a'
[[ "$TRANSPORT_COMMIT" =~ ^[0-9a-f]{40}$ && "$TRANSPORT_SHA" =~ ^[0-9a-f]{64}$ ]]
export H3_R4_TRANSPORT_RETRY_DIR="$RUNNER_TEMP/actual-native-lll-r4-transport-only-source"
place "$TRANSPORT_COMMIT" H3-Native-Current-LLL-R4T-Bounded2-Transport-Only-Exact-Corrected-Donor-Source-Only-Dec29.tar.xz "$TRANSPORT_SHA" "$H3_R4_TRANSPORT_RETRY_DIR"
bash "$H3_R4_TRANSPORT_RETRY_DIR/run-native-LLL-R4-bounded2-transport-donor-final-only-dec29.sh"

