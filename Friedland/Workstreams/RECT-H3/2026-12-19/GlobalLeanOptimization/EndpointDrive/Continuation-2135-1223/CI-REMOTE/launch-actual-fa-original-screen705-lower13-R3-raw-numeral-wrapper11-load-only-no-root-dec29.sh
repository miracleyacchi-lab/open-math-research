#!/usr/bin/env bash
# DORMANT source only. Exact immutable accepted cold25 then prior raw prefix6/sharedAB
# and ONLY new transformed14 (wrapper11 actual load-only). No root or FC, no old proof replay.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${GITHUB_SHA:?}" "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${GITHUB_REPOSITORY:?}" "${GITHUB_REF_NAME:?}"
test "$GITHUB_REPOSITORY" = miracleyacchi-lab/open-math-research
test "$GITHUB_REF_NAME" = research/rect-h3-global-lean-plan-20261219
root=Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223/CI-REMOTE
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
base="$RUNNER_TEMP/lower13-native-immutable-inputs-$GITHUB_RUN_ID"; mkdir "$base"
output="$RUNNER_TEMP/lower13-native-new-proofs-$GITHUB_RUN_ID"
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
export LOWER13_VARIANT_DIR="$base/lower13-native-variant"
place 144a4f3c24b5a69878760f84976387239c1ef8fb "$root/Inputs/H3-OriginalScreen705-Lower13-Actual-Old14-FullCI-Native-SharedAB-Variant-Core-Strict-Exact-Runner-Source-Only-Dec29.tar.xz.b64.txt" 3d07216bc81c33dcb9f12bc3a01e1a4f02357afeafd83e92df4486c43cddd0a8 "$LOWER13_VARIANT_DIR"
export LOWER13_ORIGINAL_RAW_DONOR_DIR="$base/lower13-held-original-raw2"
place 144a4f3c24b5a69878760f84976387239c1ef8fb "$root/Inputs/H3-OriginalScreen705-CrossRange-Exact-Two-Held-Original-Body-Donors-Lower13-Source-Input-Only-Dec29.tar.xz.b64.txt" 243874c45cb94e883867fba67f8fcab0c99aeb9e447943a0c9aee8ac6d9b7605 "$LOWER13_ORIGINAL_RAW_DONOR_DIR"
export LOWER13_PURE8_ACTUAL_DIR="$base/lower13-pure8-actual-load-only"
place 3e218c5ce0bbade93571754145145abf4ca2466a "$root/Returns/H3-OriginalScreen705-AtLeast13-Exact-Pure8-Actual-Strict-Type-Independent-K-Dec29.tar.xz.b64.txt" b82f8fe07deff150c6afa43eba3af55c6ba148969279b537c6186c6a04ccde17 "$LOWER13_PURE8_ACTUAL_DIR"
export LOWER13_U4_RESTORE_SOURCE_DIR="$base/lower13-accepted-U4-prefix6-sharedAB-source"
place abdde9502751b50b1b5a6764fdded7d923bdf828 "$root/H3-U4-Actual-Shared798-Effective3798-Adjusted007-012-Exact2667-Selective223-Owner-SourceOnly-Dec29.tar.xz" 8233d2527de21ee992232e0194ada4d403b75778ae7bbf0af6ecc3a7d9f19cf0 "$LOWER13_U4_RESTORE_SOURCE_DIR"
export LOWER13_U4_RESTORE_PACK="$LOWER13_U4_RESTORE_SOURCE_DIR.tar.xz"
export LOWER13_WRAPPER11_ACTUAL_DIR="$base/lower13-actual-wrapper11-load-only"
place 26bc2c17ba52b5140f60e9fddfb911c88a08cf44 "$root/Returns/H3-Actual-Original-Screen705-Lower13-ActualExactOriginal705NativeScalarArgumentReceiptsAboveThirteenDec29-Dec29.tar.xz.b64.txt" 770a323ff7b0d097c5571425f1d9fac3b5cdb07c34c06904530171b8fa6606fb "$LOWER13_WRAPPER11_ACTUAL_DIR"
export LOWER13_R2_ENTRYPOINT_PATCH_DIR="$base/lower13-R2-entrypoint-only"
place 0a0f76ac380b596125a05ebc03b972e5241d47d1 "$root/Inputs/H3-OriginalScreen705-Lower13-R2-Observed-Root-Main-Only-Exact-Wrapper11-LoadOnly-SourceOnly-Dec29.tar.xz.b64.txt" f273926db4c606ab6fec76cd7e9400ac8e3d5b27525a1325d6e624932ac77ea4 "$LOWER13_R2_ENTRYPOINT_PATCH_DIR"
export LOWER13_R3_NUMERAL_PATCH_DIR="$base/lower13-R3-observed-raw-numeral-only"
place "$GITHUB_SHA" "$root/Inputs/H3-OriginalScreen705-Lower13-R3-Observed-Raw-Literal-Only-Exact-Metadata17-Prior-Wrapper11-LoadOnly-SourceOnly-Dec29.tar.xz.b64.txt" 3829b66cacb38575df1671fc1c09d36680323228ce4ce5809006664b8ce6bef5 "$LOWER13_R3_NUMERAL_PATCH_DIR"
export LOWER13_NEW_OUTPUT_DIR="$output"
export LOWER13_NATIVE_MIB=12800 LOWER13_NATIVE_MIN_FREE_KIB=14000000
export H3_ACTUAL_OUTPUT_DIR="$RUNNER_TEMP/lower13-actual-historical-e30-physical-logs-$GITHUB_RUN_ID"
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
export LOWER13_VERIFIED_E30_LEAN_PATH="$baseLP"
export H3_VERIFIED_REAL_PROVIDERS="$baseLP" LEAN_PATH="$baseLP" LEAN_KERNEL_PATH="$baseLP"
printf '%s\n' 'ACTUAL_LOWER13_HISTORICAL_E30_RAW_ONLY_BASE_READY_NO_NEW_MATH_YET' | tee "$delivery/lower13-cold-base-ready.log"
# Gate fresh runner memory immediately before new native proof work. Runtime + actual RSS
# are bounded with the original verified process watcher, and no repeated proof is attempted.
(cd "$work/first-input";sha256sum -c --quiet SHA256SUMS)
test -f "$watch"
awk '/^MemAvailable:/{ok=($2>=14000000)}END{exit !ok}' /proc/meminfo
printf '%s  %s\n' 10fb6abc3cc22b09dd1c6d9e9db4297d65c9f6422f2645173d5ce590c04a6215 "$LOWER13_R3_NUMERAL_PATCH_DIR/run-lower13-R3-observed-exact-raw-numeral-wrapper11-load-only.sh" | sha256sum -c -
python3 "$watch" 13500000000 2000 "$RUNNER_TEMP/lower13-native-math.outer.log" bash "$LOWER13_R3_NUMERAL_PATCH_DIR/run-lower13-R3-observed-exact-raw-numeral-wrapper11-load-only.sh"
