#!/usr/bin/env bash
# DORMANT source only. Exact already verified historical e30 raw-only cold25, then
# separately gated Biplane68 exact632 and new Active29 Integer/Init-shape/sound phases.
# Old31+9 and pure2 load-only. No root or FC.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${GITHUB_SHA:?}" "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_REF_NAME:?}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
base="$RUNNER_TEMP/fa-geometry-native-immutable-inputs-$GITHUB_RUN_ID"
mode="${1:?prepare, biplane, or active}"
[[ "$mode" == prepare || "$mode" == biplane || "$mode" == active ]]
if [[ "$mode" == prepare ]];then
mkdir "$base"
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --retry-connrefused --connect-timeout 30 --max-time 180 "$1" -o "$2"; }
# Exact ledger checked safely before extracting any file. No symlinks, special entries,
# path escape, checksum mismatch, or duplicate member acceptance.
place() {
 local commit="$1" path="$2" sha="$3" d="$4"
 [[ "$commit" =~ ^[a-f0-9]{40}$ && "$sha" =~ ^[a-f0-9]{64}$ ]]
 get "$raw/$commit/$path" "$d.transport"
 if [[ "$path" == *.b64.txt ]];then
   base64 -d "$d.transport" > "$d.tar.xz"
 else
   mv "$d.transport" "$d.tar.xz"
 fi
 printf '%s  %s\n' "$sha" "$d.tar.xz"|sha256sum -c -
 python3 - "$d.tar.xz" "$d" <<'PYPLACE'
from pathlib import Path,PurePosixPath
import hashlib,tarfile,sys,re
p,d=map(Path,sys.argv[1:]);assert 0<p.stat().st_size<2*1024*1024 and not d.exists()
H=lambda b:hashlib.sha256(b).hexdigest()
def norm(n):
 q=PurePosixPath(n);assert not q.is_absolute() and '..' not in q.parts
 s=str(q);assert s!='.';return s
with tarfile.open(p,'r:xz')as t:
 data={}
 for e in t:
  if e.isdir():
   q=PurePosixPath(e.name);assert not q.is_absolute() and '..'not in q.parts;continue
  n=norm(e.name);assert e.isfile() and n not in data and 0<=e.size<=4*1024*1024
  data[n]=t.extractfile(e).read();assert len(data[n])==e.size
 rows={}
 for l in data['SHA256SUMS'].decode().splitlines():
  h,n=l.split('  ',1);n=norm(n)
  assert re.fullmatch('[0-9a-f]{64}',h) and n not in rows;rows[n]=h
 assert set(data)==set(rows)|{'SHA256SUMS'} and all(H(data[n])==h for n,h in rows.items())
 d.mkdir()
 for n,b in data.items():
  o=d/n;o.parent.mkdir(parents=True,exist_ok=True);o.write_bytes(b)
 print('EXACT_SOURCE_INPUT_LEDGER',p.name,len(rows),H(p.read_bytes()),flush=True)
PYPLACE
 (cd "$d";sha256sum -c --quiet SHA256SUMS)
}
# Exact historical parent donor; do not require the official active root to stay at e30.
get "$raw/14edd35647f4db41a20f40f905e4a638f5d20c03/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/H3-UNIFIED-RESTORE-MANIFEST-P60-2135.json" "$base/actual-historical-e30-manifest.json"
printf '%s  %s\n' 0e33e2747f313eb25e4f49f0179c5452ed7c85b6104fcd9f64d1addb521694b0 "$base/actual-historical-e30-manifest.json" | sha256sum -c -
python3 - "$base/actual-historical-e30-manifest.json" <<'PYHIST'
import json,sys
m=json.load(open(sys.argv[1]));q=m[max(k for k,v in m.items() if k.startswith('current_counts_') and isinstance(v,dict) and 'raw'in v)]
assert int(m['revision'])==682 and q['raw']=='e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898'
print('HISTORICAL_ACTUAL_E30_IMMUTABLE_ORIGINAL_DONOR_PIN_ONLY')
PYHIST
export H3_REVIEWED_DRAFT_DIR="$base/actual-LLR-graft-old-exact-native"
place 255a2d5642ffbb5a3503f452fce20b01606a56b9 "$root/H3-Native-Current-LLL-15-Or11-Original-ArbitraryScope-Exact-One-Hydration-Remote-Source-Only-Dec29.tar.xz" b56ac4964c91a686d925c2699f91b7c911a3dce74a3f25edf690e1d98941d33c "$H3_REVIEWED_DRAFT_DIR"
export H3_R4_SOURCE_DIR="$base/actual-LLR-graft-r4-donor-final-old"
place adae1661f87028ba6c4551285579093ff6c87c7d "$root/H3-Native-Current-LLL-R4-Alpha6-And-ImplicitAxes2-Only-New-Donor-Final-Source-Only-Dec29.tar.xz" f7e574f56d0a98b6922a0a096a722e87a09d72c033ee7f7f5835382d17cc0fd2 "$H3_R4_SOURCE_DIR"
export H3_R4_TRANSPORT_RETRY_DIR="$base/actual-LLR-graft-r4t-old-transport"
place a1db304e319de8c8d81b40ea09aebedcc4396e7e "$root/H3-Native-Current-LLL-R4T-Bounded2-Transport-Only-Exact-Corrected-Donor-Source-Only-Dec29.tar.xz" c1f932357101c37d1bd4a94119b72b43f941327223aca7aa865494bd6176913a "$H3_R4_TRANSPORT_RETRY_DIR"
export H3_LOW_D_SOURCE_DIR="$base/actual-LLR-old-exact-low-d"
place 0f1918bb7824f6c4f69cb15d7d899a5e5a696b48 "$root/H3-U2-Native-High-Right-Low-Defect-2-4-Width3499-Pivot184-R2-Only-Observed-Receipt-FQN-Source-Only-Dec29.tar.xz" b88c2012f311611d39a9638b0de50386b3e0209e391d22b4d03fc8cbdada5027 "$H3_LOW_D_SOURCE_DIR"
export H3_LLR_COLD7_SOURCE_DIR="$base/actual-LLR-cold7-verified-original-source"
place 5ec4c9f176310807fb06674d81317fa4a762be42 'CI-REMOTE/H3-Actual-Native-LLR-Final-Exact-7-Raw-Overlay-On-Actual-Cold16-R4T-Restoration-Source-Dec29.tar.xz' 0e9e3c971dd639d056857c5c989da0554ff77a58d2067efa3bfca5dafa0881eb "$H3_LLR_COLD7_SOURCE_DIR"
export H3_SQUARE_POLY_SOURCE_DIR="$base/actual-native-square-poly-on-LLR-source"
place '26eab1b8c3706c10a434c4cd28a0a72aa12c6b38' "$root/H3-Native-LLL-Square43-Poly47-On-0bbad5ed-R2-Observed-Metadata-Key-Only-Source-Only-Dec29.tar.xz" '74a2b23df86a64955b905cdd528c9964dfaffcad7a00d0d8292c530265d9a616' "$H3_SQUARE_POLY_SOURCE_DIR"
export H3_PIECEWISE_SOURCE_DIR="$base/actual-native-piecewise-low-on-e30-source"
place '8a15b6a7eaf732e5604e10c8a25ee41af60d8b7e' "$root/H3-Native-LLL-e30a5a4f-PiecewiseHighLeft-and-ModerateLow8-13-ExactFourStages-SourceOnly-Dec29.tar.xz" f60efbe37481961ae8242127a7ec1b10de3eb6a29007663e8b40c065e15df70f "$H3_PIECEWISE_SOURCE_DIR"
export FA_GEOMETRY_OUTER_INPUT_DIR="$base/geometry-source-inputs"
place ef8173c047d3be3b1fb0ec47e176d835f226f1d1 "$root/Inputs/H3-FA-Biplane68-Active29-Shared-Historical-E30-Cold25-Exact-Map-Restore-Outer-Input-SourceOnly-Dec29.tar.xz.b64.txt" 75801f07ebfd5b44e681d2c7434c885cac12ca4e310783e8ab474c3e0d813ae9 "$FA_GEOMETRY_OUTER_INPUT_DIR"
export ACTIVE29_R2_PATCH_DIR="$base/R2-observed-source"
place "$GITHUB_SHA" "$root/Inputs/H3-FA-Biplane68-Active29-R2-Observed-LP-Piece-Collector-Key-Prior31-LoadOnly-SourceOnly-Dec29.tar.xz.b64.txt" c363c14153e8a6a6b413409ad3e6c500dfe36a98a1eafd91c913a3dce9f2bb02 "$ACTIVE29_R2_PATCH_DIR"
export FA_R4_EXACT_NEW_SOURCE="$base/R4-exact-new-source"
place "$GITHUB_SHA" "$root/Inputs/H3-FA-Biplane68-Active29-R4-Exact632-And-New-Integer-NativeInit-Old31-9-Pure2-LoadOnly-SourceOnly-Dec29.tar.xz.b64.txt" 7cba252d93d41f739c1545a7e1f644a590066e99054294deb2d75450024f3bdd "$FA_R4_EXACT_NEW_SOURCE"
export BIPLANE_EXACT632_PATCH_DIR="$FA_R4_EXACT_NEW_SOURCE/biplane"
export ACTIVE29_R4_SOURCE_DIR="$FA_R4_EXACT_NEW_SOURCE/active"
export BIPLANE_RUNNER_SRC="$base/biplane-prior-source"
place 7e0760ac7bd2c0f5f254cc00aef20b4b4eb65e63 "$root/Inputs/H3-Biplane37-Already-Verified-Native-Cold-Root-Direct-LoadAnd-Kernel-Runner-SOURCE-ONLY-Dec29.tar.xz.b64.txt" 79d071b01bd8ba4cc30efb420d4d2eaba56a41df65937d3109a442c52271e43e "$BIPLANE_RUNNER_SRC"
export ACTIVE29_ORIGINAL_DIR="$base/active-original-source"
place a378a6cf5b21fb11ffe4ac87cb804cb0557a8e78 "$root/Inputs/H3-FA-V24-732-735-738-Original-Active29-Three-Geometry-Sources-And-Exact-Literal-Positive-Box-Consumer-SourceOnly-Dec29.tar.xz.b64.txt" 9ac87d812a2148b1b9fac3238390f6a67a457c57e3f3e6103d3bf343dd266005 "$ACTIVE29_ORIGINAL_DIR"
export ACTIVE29_SPLIT_DIR="$base/active-split-source"
place a378a6cf5b21fb11ffe4ac87cb804cb0557a8e78 "$root/Inputs/H3-FA-V24-Active29-Exact-Split-Geometry-Then-Original-Box-Import-SourceOnly-Dec29.tar.xz.b64.txt" 6cec1e0a3f17d7ed032a00865d44d38d6cb58e9306968923e57228ca1422468b "$ACTIVE29_SPLIT_DIR"
export ACTIVE29_SCALAR_DIR="$base/active-scalar-source"
place b23e282330f79c43f565658b54fc5ffe2b7694d1 "$root/Inputs/H3-FA-V24-Active29-Original-ArbitraryQ-Place28-Same-Marks-Scalar-Spread-Budget-Consumer-SourceOnly-Dec29.tar.xz.b64.txt" e9b48fc01eda9d0610a4a5c006652cb596e844427e7c0921330cb42dfecae2cf "$ACTIVE29_SCALAR_DIR"
export ACTIVE29_RUNNER_DIR="$base/active-runner-source"
place 8e13898cc6925865c2b8a3c18007b231461d307c "$root/Inputs/H3-FA-V24-Active29-Exact-New-Six-Native-Units-On-Verified-E30-Old-Physical-Stock-Inner-Runner-SourceOnly-Dec29.tar.xz.b64.txt" 3f533bb1d72a48fe1f64a43a1893fb26cc73c30667c0277d32ad5ef1fe1c97cd "$ACTIVE29_RUNNER_DIR"
# Only immutable already-saved Biplane donor+core; no native proof re-execution here.
python3 "$BIPLANE_RUNNER_SRC/restore-biplane-donor-and-core-driver-from-exact-immutable-Git.py" "$base/biplane-restored" | tee "$base/biplane-restored-pins.log"
python3 "$FA_GEOMETRY_OUTER_INPUT_DIR/restore-exact-original-e30-map-and-fixed-stock-only-dec29.py" ef8173c047d3be3b1fb0ec47e176d835f226f1d1 "$base/geometry-stock-maps" | tee "$base/geometry-stock-maps-pins.log"
export ACTIVE29_PRIOR31_DIR="$base/prior-actual31-load-only"
python3 "$ACTIVE29_R2_PATCH_DIR/restore-exact-actual-Active29-prior31-authenticated-original-ZIP-load-only-dec29.py" "$ACTIVE29_PRIOR31_DIR" | tee "$base/actual31-prior-load-only.log"
export ACTIVE29_PRIOR9_PURE2_DIR="$base/prior-actual9-pure2-load-only"
python3 "$ACTIVE29_R4_SOURCE_DIR/restore-exact-actual-Active29-prior9-and-pureInit2-load-only-dec29.py" "$ACTIVE29_PRIOR9_PURE2_DIR" | tee "$base/actual9-pure2-load-only.log"
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/fa-geometry-actual-historical-e30-physical-logs-$GITHUB_RUN_ID"
# Reuse the exact independently successful raw-only cold25 source method.
# The U4 observed transport-only correction only strips inherited empty LEAN_PATH
# and verifies every original path; no changed math, no old proof materialization.
get "$raw/abdde9502751b50b1b5a6764fdded7d923bdf828/$root/prepare-exact-native-original-physical-bounded2-only-no-inherited-empty-dec29.sh" "$base/prepare-exact-no-inherited-empty.sh"
printf '%s  %s\n' 87cfb81ae97c8c9b667cfaeb26358f8b215d57d3ae37c065b94d441e2d7e075a "$base/prepare-exact-no-inherited-empty.sh" | sha256sum -c -
source "$base/prepare-exact-no-inherited-empty.sh"
A=NativeFiveAfterActualOriginalArbitraryScopeSecondLeftOnExactCurrentDec29
P=NativeFiveAfterActualOriginalSecondHighRightSevenThrough184Width3499Dec29
Dmod=ActualOriginalSecondAnyScopeSquareAndDedicatedExactGuardAfterCurrentNativeDec29
F=NativeFiveAfterActualOriginalSquareAndDedicatedSecondLeftOnActualHighRight184Dec29
q="$H3_SQUARE_POLY_SOURCE_DIR"
: "${H3_PIECEWISE_SOURCE_DIR:?}"
oldcold="$H3_PIECEWISE_SOURCE_DIR"
# Physically rehydrate prior exact cold14 plus two ACTUAL verified R4T raw
# modules only. No old R4T math, metadata selector, donor or K repeated.
python3 "$draft/restore-actual-both-U2-second-leaves-one-extra-native-root-public-commit-dec29.py" "$work/IW-FA-current-fresh-cold" "$work/BOTH-current-fresh-cold" | tee "$delivery/actual-current-BOTH-cold14.log"
python3 "$q/restore-actual-native-R4T-LLL-final-and-donor-over-cold14-dec29.py" "$work/BOTH-current-fresh-cold" "$work/LLL-current-fresh-cold16" | tee "$delivery/actual-current-R4T-cold16.log"
anchor="$work/LLL-current-fresh-cold16/derived/$A.olean"
a9="$work/BOTH-current-fresh-cold/derived/NativeFiveAfterBothSecondLeavesIntegralWide29Sector40OnExactCurrentDec29.olean"
: "${H3_LOW_D_SOURCE_DIR:?}" "${H3_LLR_COLD7_SOURCE_DIR:?}"
python3 "$H3_LLR_COLD7_SOURCE_DIR/restore-actual-native-LLR-final-ABC-and-three-old-over-cold16-dec29.py" "$anchor" "$a9" "$work" "$H3_LOW_D_SOURCE_DIR" "$work/LLR-current-fresh-cold23" | tee "$delivery/actual-current-LLR-cold23.log"
parent="$work/LLR-current-fresh-cold23/derived/$P.olean"
cp "$work/LLR-current-fresh-cold23/ACTUAL-NEWER-PARENT-RESTORE-RECEIPT.json" "$delivery/"
cp "$work/LLR-current-fresh-cold23/ACTUAL-FINAL-ACCEPTED-RECEIPT.json" "$delivery/ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json"
printf '%s  %s\n' 0bc7e6afd16155f86237228a8f75c8391ebcd9be02c3c74866ded78a296ea04a "$delivery/ACTUAL-LLR-PARENT-ACCEPTED-RECEIPT.json" | sha256sum -c -

printf '%s  %s\n' 0bbad5ed8740e003ba8520941d1b0a388ab7c823ba01bc27dae2697687e48a89 "$parent" | sha256sum -c -
test "$(wc -c < "$parent")" -eq 14840
cp "$work/LLL-current-fresh-cold16/ACTUAL-CURRENT-NATIVE-LLL-R4T-FRESH-RAW-RESTORE-RECEIPT.json" "$delivery/"
cp "$work/actual-runtime-sha.log" "$delivery/"
baseLP="$(cat "$work/LLR-current-fresh-cold23/DERIVED-PATH.txt"):$(cat "$work/LLL-current-fresh-cold16/DERIVED-PATH.txt"):$(realpath "$work/objects"):$(cat "$work/external-first-anchor-path.txt"):$STANDARD_LP"
python3 "$oldcold/restore-actual-native-square-poly-donor-final-over-cold23-dec29.py" "$parent" "$oldcold/publish-only-actual-native-square-poly-on-LLR-R2-stages-dec29.py" "$work/LLL-SQUARE-POLY-current-fresh-cold25" | tee "$delivery/actual-current-square-poly-cold25.log"
sqDir="$work/LLL-SQUARE-POLY-current-fresh-cold25/derived"
cp "$work/LLL-SQUARE-POLY-current-fresh-cold25/ACTUAL-SQUARE-POLY-COLD25-RESTORE-RECEIPT.json" "$delivery/"
cp "$work/LLL-SQUARE-POLY-current-fresh-cold25/ACTUAL-SQUARE-POLY-FINAL-ACCEPTED-RECEIPT.json" "$delivery/"
e30="$sqDir/$F.olean"
sqRaw="$sqDir/$Dmod.olean"
bRaw="$work/LLR-current-fresh-cold23/derived/ActualNativeW193FortiethGateAndOriginalSector40DirectNecessaryConditionConsumeTheExistingPure3499BoundDec29.olean"
printf '%s  %s\n' e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898 "$e30" 02c55d56ea37d70140f20c49faadf62a726e7a4396abb8fda09485e8b7f330ec "$sqRaw" c8a9ac3a9960f026cca32831ebac5bf9c6d92d5c16fb90f2e960e03cdec72e9f "$bRaw" | sha256sum -c -
baseLP="$sqDir:$baseLP"
# Fixed runtime guard matches actual accepted U4 successful runner.
fixed_bin="$(realpath "$LEAN_FIXED_BIN")"; fixed_sysroot="$(realpath "$fixed_bin/..")"
test -x "$fixed_bin/leanchecker"
test "$(realpath "$(env -u LEAN_SYSROOT "$fixed_bin/lean" --print-prefix)")" = "$fixed_sysroot"
export PATH="$fixed_bin:$PATH" LEAN_SYSROOT="$fixed_sysroot" LEAN_NUM_THREADS=1
test "$(realpath "$(command -v lean)")" = "$(realpath "$fixed_bin/lean")"
test "$(realpath "$(lean --print-prefix)")" = "$fixed_sysroot"
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'

# Persist only exact control paths from this successful cold restore for separate
# sequential workflow stages, not proof output or credentials.
export BIPLANE_MODE=select
export BIPLANE_DONOR45_DIR="$base/biplane-restored/donor45"
export BIPLANE_CORE_PREFLIGHT_DIR="$base/biplane-restored/core-preflight"
export BIPLANE_NATIVE_RAW_MAP="$base/geometry-stock-maps/ACTUAL-NATIVE-IMPORTED-RESEARCH-FOR-ALL-REACHED-FOREIGN-NAMES.json"
export BIPLANE_FIXED_STOCK_MAP="$base/geometry-stock-maps/original-fixed-runtime-and-4873-standard-attested-facets.json.gz"
export BIPLANE_NATIVE_LEAN_PATH="$baseLP"
# Original cwd and separate actual project/std paths captured BEFORE leaving
# historical preparation. Only Biplane path metadata fix consumes them later.
export FA_GEOMETRY_ORIGINAL_PREPARE_CWD="$(pwd)"
export FA_GEOMETRY_ORIGINAL_NATIVE_WORK="$work"
export FA_GEOMETRY_ORIGINAL_FULL_LP="$baseLP"
export FA_GEOMETRY_ORIGINAL_STANDARD_LP="$STANDARD_LP"
suffix=":$STANDARD_LP"
[[ "$baseLP" == *"$suffix" ]]
export FA_GEOMETRY_ORIGINAL_PROJECT_LP="${baseLP%"$suffix"}"
export BIPLANE_OUTPUT_DIR="$RUNNER_TEMP/fa-geometry-biplane-new-only-$GITHUB_RUN_ID"
export ACTIVE29_VERIFIED_E30_LEAN_PATH="$baseLP"
export ACTIVE29_OUTPUT="$RUNNER_TEMP/fa-geometry-active29-new-only-$GITHUB_RUN_ID"
export ACTIVE29_MIB=12800 ACTIVE29_MIN_FREE_KIB=14000000
export H3_VERIFIED_REAL_PROVIDERS="$baseLP" LEAN_PATH="$baseLP" LEAN_KERNEL_PATH="$baseLP"
(cd "$work/first-input";sha256sum -c --quiet SHA256SUMS);test -f "$watch"
printf '%s
' 'ACTUAL_SHARED_FA_E30_RAW_ONLY_COLD25_VERIFIED_NO_NEW_MATH_NO_U4_PREFIX' | tee "$delivery/fa-geometry-cold-base-ready.log"
# All values constructed by this exact script and existing verified restore.
: > "$base/verified-e30.env"
for k in PATH LEAN_SYSROOT LEAN_NUM_THREADS LEAN_PATH LEAN_KERNEL_PATH H3_VERIFIED_REAL_PROVIDERS BIPLANE_MODE BIPLANE_DONOR45_DIR BIPLANE_CORE_PREFLIGHT_DIR BIPLANE_NATIVE_RAW_MAP BIPLANE_FIXED_STOCK_MAP BIPLANE_NATIVE_LEAN_PATH BIPLANE_OUTPUT_DIR BIPLANE_RUNNER_SRC FA_R4_EXACT_NEW_SOURCE BIPLANE_EXACT632_PATCH_DIR ACTIVE29_R4_SOURCE_DIR ACTIVE29_PRIOR9_PURE2_DIR ACTIVE29_ORIGINAL_DIR ACTIVE29_SPLIT_DIR ACTIVE29_SCALAR_DIR ACTIVE29_RUNNER_DIR ACTIVE29_R2_PATCH_DIR ACTIVE29_PRIOR31_DIR FA_GEOMETRY_ORIGINAL_PREPARE_CWD FA_GEOMETRY_ORIGINAL_NATIVE_WORK FA_GEOMETRY_ORIGINAL_FULL_LP FA_GEOMETRY_ORIGINAL_STANDARD_LP FA_GEOMETRY_ORIGINAL_PROJECT_LP ACTIVE29_VERIFIED_E30_LEAN_PATH ACTIVE29_OUTPUT ACTIVE29_MIB ACTIVE29_MIN_FREE_KIB H3_ACTUAL_OUTPUT_DIR;do printf 'export %s=%q
' "$k" "${!k}" >> "$base/verified-e30.env";done
printf 'watch=%q
e30=%q
' "$watch" "$e30" >> "$base/verified-e30.env"
(cd "$base";sha256sum verified-e30.env > verified-e30.env.sha)
else
 (cd "$base";sha256sum -c verified-e30.env.sha)
 source "$base/verified-e30.env"
 # Independent gate after earlier lane failure; exact historical root raw, fixed
 # executable and old native LP still identical. Biplane output NEVER in Active LP.
 printf '%s  %s
' e30a5a4f4f41d93d23b8ab875994fbd529eb9fe84f804b988e6629b4efa76898 "$e30" e8baaa71855a616dc351028f3ad2200051b0671f423a1696a100e809302d5550 "$(command -v lean)" | sha256sum -c -
 test -f "$watch";test -x "$(command -v leanchecker)"
 awk '/^MemAvailable:/{ok=($2>=14000000)}END{exit !ok}' /proc/meminfo
 if [[ "$mode" == biplane ]];then
   (cd "$BIPLANE_RUNNER_SRC";sha256sum -c --quiet SHA256SUMS)
   # The observed failed path assertion is operational only. Capture actual
   # prepared cwd, preserve every existing directory and first resolution order.
   # Any missing project/required fixed main or native provider fails closed.
   if ! (cd "$FA_GEOMETRY_ORIGINAL_PREPARE_CWD"; python3 "$ACTIVE29_R2_PATCH_DIR/normalize-exact-captured-original-biplane-native-LP-source-only-dec29.py" \
       "$FA_GEOMETRY_ORIGINAL_NATIVE_WORK" "$FA_GEOMETRY_ORIGINAL_PROJECT_LP" \
       "$FA_GEOMETRY_ORIGINAL_STANDARD_LP" "$FA_GEOMETRY_ORIGINAL_FULL_LP" "$base/R2-normalized-biplane-LP") > "$base/biplane-R2-lp-normalization.log" 2>&1; then
     cat "$base/biplane-R2-lp-normalization.log";exit 1
   fi
   cat "$base/biplane-R2-lp-normalization.log"
   export BIPLANE_NATIVE_LEAN_PATH="$(cat "$base/R2-normalized-biplane-LP/EXACT-NORMALIZED-EXISTING-LP.txt")"
   python3 "$watch" 13500000000 1400 "$RUNNER_TEMP/fa-geometry-biplane.outer.log" bash "$BIPLANE_EXACT632_PATCH_DIR/run-biplane37-on-already-verified-native-cold-root-R4-exact632-no-old-replay.sh"
 else
   [[ "$ACTIVE29_VERIFIED_E30_LEAN_PATH" != *"$BIPLANE_OUTPUT_DIR"* ]]
   (cd "$ACTIVE29_RUNNER_DIR";sha256sum -c --quiet SHA256SUMS)
   python3 "$watch" 13500000000 4200 "$RUNNER_TEMP/fa-geometry-active29.outer.log" bash "$ACTIVE29_R4_SOURCE_DIR/run-active29-R4-new-integer-native-init-shape-sound-prior31-9-pure2-load-only-dec29.sh"
 fi
fi
