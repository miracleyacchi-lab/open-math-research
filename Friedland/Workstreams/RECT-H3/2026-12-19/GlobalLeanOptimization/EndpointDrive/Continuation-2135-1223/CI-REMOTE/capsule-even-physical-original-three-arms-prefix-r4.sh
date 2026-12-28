#!/usr/bin/env bash
# Exact shared original common field to actual Grid. No runner Git/cache/artifact write.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_SHA:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-ci-even-physical-prefix.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
export LC_ALL=C
PFX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
R='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
REV0=019604cb2f260df4e8f57a1fd1d7917837a5f23f
REV1=02f1ce0e07fafe80daea1dc8111ec5c43399a7ed
OVER_REV=6c6acb986f20d5b577ac04eb3abc90a51fc416c9
OVER3_REV=ec9417e3b1367d54b489093c06bc4e4a95110a94
OVER4_REV=9c246ed1263fe0200a192c5d93d173759bc0e971
OVER4=H3-CI-Even-Prefix-R4-OnlyObservedAndTransitivelyUnusedCharZero-OnePending-Dec28.tar.xz
OVER3=H3-CI-Even-Prefix-R3-OnlyTwoObservedUnusedCharZeroBinders-OnePending-Dec28.tar.xz
OVER=H3-CI-Even-Prefix-R2-ExactObservedComplexSupplyRemoved-FieldOnly-OnePending-Dec28.tar.xz
A=H3-CI-Even-Physical-Original-Three-Arms-Prefix-OnePending-17PriorRaw-12726StandardFacets-Dec28.tar.xz
ML=0df444a360eaa60ab8c11dca51a86af692955474
LVER=4.33.1
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'CI_EVEN_PREFIX run=%s attempt=%s execution_sha=%s input_archive_rev0=%s\n' "$GITHUB_RUN_ID" "${GITHUB_RUN_ATTEMPT:-}" "$GITHUB_SHA" "$REV0"
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -Pk "$W"
awk '/^MemAvailable:/{seen=1;if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9000000)}'
cd "$W"
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$REV0/$PFX/$A.part00" -o "$A.part00"
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$REV1/$PFX/$A.part01" -o "$A.part01"
printf '%s  %s\n' 2eccfc6cc95957ad52210d378ac20a137bf3ac91c28623eaa0f5dbc016d8d9ac "$A.part00" 37f877bdfe640bba3febf474afa972d6d1aca695040649e839744aad5b561120 "$A.part01" | sha256sum -c -
cat "$A.part00" "$A.part01" >"$A"
printf '%s  %s\n' 8b4294d3963590e51bfb32c6b34fe816df280d7b6988466e45fc47657f51184b "$A" |sha256sum -c -
mkdir input
tar -xJf "$A" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER_REV/$PFX/$OVER" -o "$OVER"
printf '%s  %s\n' 26782fbb80a1e0a4a8a666e3d483f924373cac76780a5716cb061ded1cf7412f "$OVER" |sha256sum -c -
tar -xJf "$OVER" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER3_REV/$PFX/$OVER3" -o "$OVER3"
printf '%s  %s\n' 823b4c30690ee20504a5d7b908050dd0e438f871129f0a86f2fd4cfba89d2a1f "$OVER3" |sha256sum -c -
tar -xJf "$OVER3" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER4_REV/$PFX/$OVER4" -o "$OVER4"
printf '%s  %s\n' c22b10860b674cab64d9e9255091ac524c8b375337042d853794736da47d3f4d "$OVER4" |sha256sum -c -
tar -xJf "$OVER4" -C input
(cd input && sha256sum -c SHA256SUMS)
python3 - <<'PYMANIFEST'
import json
from pathlib import Path
m=json.loads(Path('input/manifest.json').read_text())
assert len(m['old_parents'])==17 and len(m['new_units'])==1
assert m['standard_recursive_source_import_pin_count']==4242
assert m['standard_compiled_proof_facets']['total_rows']==12726
assert m['standard_compiled_proof_facets']['counts']=={'.olean':4242,'.olean.private':4242,'.olean.server':4242}
assert m['fixed_Lean']=='4.33.1'
assert m['fixed_Mathlib']=='0df444a360eaa60ab8c11dca51a86af692955474'
PYMANIFEST
printf 'fixed_public_lean=%s fixed_mathlib=%s\n' "$LVER" "$ML"
timeout 240 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 220 "https://github.com/leanprover/lean4/releases/download/v$LVER/lean-$LVER-linux.tar.zst" -o lean.tar.zst
printf '%s  lean.tar.zst\n' "$LDIG" | sha256sum -c -
timeout 120 tar --zstd -xf lean.tar.zst
rm -- lean.tar.zst
export PATH="$W/lean-$LVER-linux/bin:$PATH"
export LEAN_NUM_THREADS=1
lean --version | tee lean.version
grep -F "version $LVER," lean.version
command -v leanchecker
git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
timeout 150 git -C mathlib fetch --depth=1 origin "$ML"
git -C mathlib checkout --quiet --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = "$ML"
(cd mathlib && printf '%s  %s\n' 1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03 lake-manifest.json 3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71 lean-toolchain | sha256sum -c -)
mapfile -t ROOTS < <(python3 - <<'PY'
import json,re
from pathlib import Path
m=json.loads(Path('input/manifest.json').read_text())
for n in sorted(m['std_direct_sha256']):
 if n.startswith('Mathlib.'):
  assert re.fullmatch(r'[A-Za-z0-9_.]+',n)
  print(n)
PY
)
test "${#ROOTS[@]}" -gt 0
printf 'public Mathlib direct cache roots=%s\n' "${#ROOTS[@]}"
# Read pinned public Mathlib cache only; no GitHub Actions cache access.
(cd mathlib && timeout 540 lake exe cache get "${ROOTS[@]}" && git diff --exit-code -- lake-manifest.json lean-toolchain)
LP=$(cd mathlib && lake env printenv LEAN_PATH)
test -n "$LP"
export H3_STD_PATH="$LP:$W/lean-$LVER-linux/lib/lean"
export H3_WORK="$W"
export PYTHONUNBUFFERED=1
df -Pk "$W"; grep -E '^Mem(Total|Available):' /proc/meminfo
python3 -u "$W/input/run-new-units.py"
