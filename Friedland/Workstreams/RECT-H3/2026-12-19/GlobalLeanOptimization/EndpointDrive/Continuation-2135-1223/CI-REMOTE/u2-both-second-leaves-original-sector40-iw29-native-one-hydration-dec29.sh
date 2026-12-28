#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$RUNNER_TEMP" "$GITHUB_RUN_ID"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
test "$CAPSULE_PATH" = "$root"u2-both-second-leaves-original-sector40-iw29-native-one-hydration-dec29.sh
test "$(sha256sum "$(readlink -f "$0")"|cut -d' ' -f1)" = "$CAPSULE_SHA"
pack='H3-Latest-Exact-Native-FA931-Both-Second-Leaves-Original-Sector40-IW29-One-Physical-Hydration-Source-Only-Dec29.tar.xz'
D=$(mktemp -d "$RUNNER_TEMP/h3-native-both-second-sector40-source.XXXXXXXX");mkdir "$D/source"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/$root$pack" -o "$D/$pack"
test "$(wc -c < "$D/$pack")" -eq 25820
printf '%s  %s\n' 4178dd59325199985357883a267a046d1b6a3f86c11d3dd12b50e0efe06db623 "$D/$pack" | sha256sum -c -
python3 - "$D/$pack" "$D/source" <<'EXACT_TWO_LEAF_SOURCE'
import hashlib,sys,tarfile
from pathlib import Path as P
h=lambda b:hashlib.sha256(b).hexdigest();a,d=map(P,sys.argv[1:]);files={}
with tarfile.open(a,'r:xz')as t:
 for m in t:
  assert m.isfile() and P(m.name).name==m.name and m.name not in files and m.size<2000000
  files[m.name]=t.extractfile(m).read()
assert len(files)==21 and h(files['SHA256SUMS'])=='6dc270a571464c3619a6fbe90817bd1317eb6e2bfae96eb8332b0e277d5ed7fc'
led={n:s for s,n in(l.split('  ',1)for l in files['SHA256SUMS'].decode().splitlines())};assert set(led)==set(files)-{'SHA256SUMS'} and all(h(files[n])==s for n,s in led.items())
for n,b in files.items():(d/n).write_bytes(b)
EXACT_TWO_LEAF_SOURCE
export H3_REVIEWED_DRAFT_DIR="$D/source" H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/h3-native-both-second-sector40-actual-output"
bash "$H3_REVIEWED_DRAFT_DIR/run-exact-native-both-second-leaves-sector40-one-hydration-R2.sh"
