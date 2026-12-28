#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "$CAPSULE_ID" "$CAPSULE_COMMIT" "$CAPSULE_PATH" "$CAPSULE_SHA" "$RUNNER_TEMP" "$GITHUB_RUN_ID"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE/'
test "$CAPSULE_PATH" = "$root"u2-iw29-fa931-current-native-one-hydration-original-source-only-serial-dec29.sh
test "$(sha256sum "$(readlink -f "$0")"|cut -d' ' -f1)" = "$CAPSULE_SHA"
pack='H3-Shared-Native-Current-U2-LLR-IW29-FA931-Two-New-Original-Leaves-One-Physical-Hydration-Source-Only-Dec29.tar.xz'
D=$(mktemp -d "$RUNNER_TEMP/h3-shared-IW29-FA931-source.XXXXXXXX");mkdir "$D/source"
curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time 120 "https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research/$CAPSULE_COMMIT/$root$pack" -o "$D/$pack"
test "$(wc -c < "$D/$pack")" -eq 36332
printf '%s  %s\n' 5af018832acd866cd9e2ad337a8a2bc82d26093a1becfd85bb8b5f861295a594 "$D/$pack" | sha256sum -c -
python3 - "$D/$pack" "$D/source" <<'EXACT_SHARED_SOURCE'
import tarfile,sys,hashlib
from pathlib import Path as P
h=lambda b:hashlib.sha256(b).hexdigest();a,d=map(P,sys.argv[1:]);files={}
with tarfile.open(a,'r:xz')as t:
 for m in t:
  assert m.isfile() and P(m.name).name==m.name and m.name not in files and m.size<2000000
  files[m.name]=t.extractfile(m).read()
assert len(files)==33 and h(files['SHA256SUMS'])=='8070b917e4eafbcdf528256d53cb137d485396119b84aa1678cd133de0b894e4'
led={n:s for s,n in(l.split('  ',1)for l in files['SHA256SUMS'].decode().splitlines())};assert set(led)==set(files)-{'SHA256SUMS'} and all(h(files[n])==s for n,s in led.items())
for n,b in files.items():(d/n).write_bytes(b)
EXACT_SHARED_SOURCE
export H3_REVIEWED_DRAFT_DIR="$D/source" H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/h3-shared-IW29-FA931-actual-output"
bash "$H3_REVIEWED_DRAFT_DIR/run-one-native-physical-hydration-then-IW29-and-FA931-independent-early-custody.sh"
