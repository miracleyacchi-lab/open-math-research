#!/usr/bin/env bash
# Exact shared original common field to actual Grid. No runner Git/cache/artifact write.
set -euo pipefail
umask 077
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_SHA:?}"
W=$(mktemp -d "$RUNNER_TEMP/h3-ci-shared-original-grid.XXXXXXXX")
trap 'rm -rf -- "$W"' EXIT
export LC_ALL=C
PFX='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE'
R='https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research'
REV=5170f103902ed6baa49e954a9f3cce3718cf8520
OVER_REV=24a4f5e46ef39a4b4aadc12c6551688cf83ec8d7
OVER3_REV=50cc8c5142ffa940d52d4b9ed14322365ae5fcca
OVER4_REV=000cb2720507d1b9af120c4063e8315447f23303
OVER5_REV=ebf616bc6ca13f02f0c7dbfd745feeae900f59d7
OVER6_REV=96b39d5349adac1ed8b729668b8df3efdac07fb9
OVER6=H3-CI-Shared-Grid-R6-OnlyThreeObservedUnusedSimpArgs-LastGridOnePending-Dec28.tar.xz
OVER5=H3-CI-Shared-Grid-R5-ActualOnlyLiteralMappedEntryIdentities-OnePriorK-LastGridOnly-Dec28.tar.xz
OVER4=H3-CI-Shared-Grid-R4-OnlyObservedProofIrrelevantLetStyle-LastTwoNoReplay-Dec28.tar.xz
OVER3=H3-CI-Shared-Grid-R3-ActualMinorMapInfiniteRangeRepairs-TwoPriorK-LastTwoOnly-Dec28.tar.xz
OVER=H3-CI-Shared-Grid-R2-ActualLiteralMinorRepairs-TwoPriorK-FourPending-Dec28.tar.xz
A=H3-CI-Shared-Original-Extension-Grid-6Pending-4ExactNative-10938StandardFacets-Dec28.tar.xz
ML=0df444a360eaa60ab8c11dca51a86af692955474
LVER=4.33.1
LDIG=890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235
printf 'CI_GRID run=%s attempt=%s execution_sha=%s input_archive_rev=%s\n' "$GITHUB_RUN_ID" "${GITHUB_RUN_ATTEMPT:-}" "$GITHUB_SHA" "$REV"
nproc; grep -E '^Mem(Total|Available):' /proc/meminfo; df -Pk "$W"
awk '/^MemAvailable:/{seen=1;if($2<7500000)bad=1} END{exit(!seen||bad)}' /proc/meminfo
df -Pk "$W" | awk 'NR==2{exit($4<9000000)}'
cd "$W"
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$REV/$PFX/$A" -o "$A"
printf '%s  %s\n' c51f0519975ce073b24634f85a86648798a39c79e43cdfba19b75432a251bce6 "$A" | sha256sum -c -
mkdir input
tar -xJf "$A" -C input
# Use the two actually returned field raw objects, only four pending targets.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER_REV/$PFX/$OVER" -o "$OVER"
printf '%s  %s\n' ec60cf4fd6a13807a3c82e54df7950d06cbf85a793fdae51f221586948ca0995 "$OVER" | sha256sum -c -
tar -xJf "$OVER" -C input
# Literal arms and zero-annihilator rank actually returned K; only last two sources.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER3_REV/$PFX/$OVER3" -o "$OVER3"
printf '%s  %s\n' 0df04a056fa8d0cb2990bf642b48f57480b9b7ae7dbb7ca6d0c16b6dc24738ca "$OVER3" | sha256sum -c -
tar -xJf "$OVER3" -C input
# Only actual R3 linter repair, previous eight raw parents retained.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER4_REV/$PFX/$OVER4" -o "$OVER4"
printf '%s  %s\n' 656ac31fd52055e39d90a037ef1d35f77f58d6d2d7236f5f83a57c5a4cbbc800 "$OVER4" | sha256sum -c -
tar -xJf "$OVER4" -C input
# Exact prior minor specialization K, only final bounded original Grid new.
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER5_REV/$PFX/$OVER5" -o "$OVER5"
printf '%s  %s\n' 119be80262578ff0fb5c9c727ad178f7f83f7b0ff9e9a90a63dc8a9446f45644 "$OVER5" |sha256sum -c -
tar -xJf "$OVER5" -C input
timeout 45 curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --max-time 40 "$R/$OVER6_REV/$PFX/$OVER6" -o "$OVER6"
printf '%s  %s\n' 931757b62158d3310903a43e0268ac0b5b8c6c1a927ef7b91d3bb6a15d3f7610 "$OVER6" |sha256sum -c -
tar -xJf "$OVER6" -C input
(cd input && sha256sum -c SHA256SUMS)
python3 - <<'PYMANIFEST'
import json
from pathlib import Path
m=json.loads(Path('input/manifest.json').read_text())
assert len(m['old_parents'])==9 and len(m['new_units'])==1
assert all(n not in m['new_units'] for n in m['R5_accepted_old_no_recompile'])
assert m['standard_recursive_source_import_pin_count']==3646
assert m['standard_compiled_proof_facets']['total_rows']==10938
assert m['standard_compiled_proof_facets']['counts']=={'.olean':3646,'.olean.private':3646,'.olean.server':3646}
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
