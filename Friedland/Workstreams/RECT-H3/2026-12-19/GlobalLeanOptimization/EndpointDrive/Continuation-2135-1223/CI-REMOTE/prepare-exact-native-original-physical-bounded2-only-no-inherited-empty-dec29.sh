#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${RUNNER_TEMP:?}" "${GITHUB_RUN_ID:?}" "${H3_REVIEWED_DRAFT_DIR:?}" "${H3_ACTUAL_OUTPUT_DIR:?}"
draft=$(realpath "$H3_REVIEWED_DRAFT_DIR"); delivery=$(realpath -m "$H3_ACTUAL_OUTPUT_DIR")
(cd "$draft";sha256sum -c SHA256SUMS)
mkdir "$delivery"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
work=$(mktemp -d "$RUNNER_TEMP/h3-r6-exact-shared-u2-physical.XXXXXXXX")
cd "$work"
mkdir input base-input rt data-parts
df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo
# Actual standard runner was measured over 84GB. Do not start if runner
# lacks room to hold exact 5GiB native + pinned standard + runtime/cache.
test "$(df -Pk "$work" | awk 'END {print $4}')" -ge 25165824
get() { curl --proto '=https' --tlsv1.2 -fsSL --retry 2 --connect-timeout 30 --max-time "${3:-120}" "$1" -o "$2"; }
raw=https://raw.githubusercontent.com/miracleyacchi-lab/open-math-research
while read -r part bytes sha;do
    get "$raw/cc10f959ade669a7c35015872e7473c924a87dcb/$root/CI-REMOTE/$part" "data-parts/$part"
    test "$(wc -c < "data-parts/$part")" = "$bytes"
    printf '%s  data-parts/%s\n' "$sha" "$part" | sha256sum -c -
done <<'PARTS'
u4-native-six-eighth-external-data.tar.xz.part000 100000 46962ce20b6630d0059415eeb9053d93cf36f30f49794989b0b2bf7cfd311138
u4-native-six-eighth-external-data.tar.xz.part001 100000 9610e26ec31697d1873fa1311f4e028b076a39f077c356fe6ca59fa3ec80167e
u4-native-six-eighth-external-data.tar.xz.part002 100000 f87eb69e8866ada198b33f18c6c94e879013e96eb27f0adfc2e50bcfd7d04f16
u4-native-six-eighth-external-data.tar.xz.part003 100000 fae1aeb79687a9d1fce7ce3dcfff18d9a8bca49be8fb5d835b9ab8a31f764c26
u4-native-six-eighth-external-data.tar.xz.part004 100000 7daf5c8780f3a49107448a88bf42abb1347c3019a551df91e0812bb9a659d5ce
u4-native-six-eighth-external-data.tar.xz.part005 100000 0800d828ee6f9563f059e1b1e278f8ce4b42c0582ff3595b3ef7cd1d256ab9dd
u4-native-six-eighth-external-data.tar.xz.part006 100000 d28179ff336ada61f1720eb9d42077b4708409dad287f2bd2db6783dbd22b881
u4-native-six-eighth-external-data.tar.xz.part007 100000 58e49dd6d6650ff6e4f376cc0d352a57ec0723895547c450967f85ef3762ab6f
u4-native-six-eighth-external-data.tar.xz.part008 100000 30bad8dac0139e11273f1ee8733629e1f07cea5011931f2d3b044e4f8b71aa3b
u4-native-six-eighth-external-data.tar.xz.part009 30812 2c3fc68243a83d836d1c79a8d1703db8dd6d4bf7a7b853ed050daa23ab9cd0b9
PARTS
cat data-parts/u4-native-six-eighth-external-data.tar.xz.part* > native-data.tar.xz
printf '%s  native-data.tar.xz\n' 'b5ed166011aa6f91b8ed4f6b5a99f70790661a971f7aa0240afa80d92630c6e9' | sha256sum -c -
tar -xJf native-data.tar.xz -C input
(cd input;sha256sum -c INPUT-SHA256SUMS)
# Only confirmed missing native frontend supplemental facets of one helper:
# four immutable original P61 members, no generated/fabricated side object.
mkdir transport-r3
get "$raw/cc10f959ade669a7c35015872e7473c924a87dcb/$root/CI-REMOTE/u4-native-six-eighth-four-exact-original-facets-r3.tar.xz" native-facets-r3.tar.xz
printf '%s  native-facets-r3.tar.xz\n' 'aae745f1219b508be85f40b34a1307400b337cd93f56f1937a61542338ce75ad' | sha256sum -c -
tar -xJf native-facets-r3.tar.xz -C transport-r3
(cd transport-r3;sha256sum -c SHA256SUMS)
# Fail closed on original source hash; preserve original script in place.
printf '%s  %s\n' 3a76c5ac5dac64309b735705f80ecf85d6b04ebde4d74f665bd1f9fa9debf668 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py | sha256sum -c -
cp "$H3_R4_TRANSPORT_RETRY_DIR/restore-and-verify-actual-native-six-eighth-r3-bounded2.py" transport-r3/restore-and-verify-actual-native-six-eighth-r3-bounded2.py
printf '%s  %s\n' f2240965d3cd6e8367f9cc2f1386d8d6b4bb308c3fe76fd8e883b7f4cc9b99d7 transport-r3/restore-and-verify-actual-native-six-eighth-r3-bounded2.py | sha256sum -c -


# Input source receipt file pinned by the reviewed script, no private access.
mkdir first-input
get "$raw/45133e989cefe3fac8a03202d6dfb125a368b51a/$root/CI-REMOTE/u1-original-first-direct-pre-eighth-joint-r4-inputs-dec28.tar.xz" first-input.tar.xz 300
printf '%s  first-input.tar.xz\n' 'cadc78ab2fb8fe88e19b20f1dc1472fb0b7a5733adca6944022b3e67615b2ae6' | sha256sum -c -
tar -xJf first-input.tar.xz -C first-input
(cd first-input;sha256sum -c SHA256SUMS)
printf '%s  %s\n' c70b2fb7087578696f65b3e27d2a5a8bdbbbaf61f30e32257e4f666dfda49cab first-input/restore-original-first-anchor-exact-r4.py | sha256sum -c -
cp "$H3_R4_TRANSPORT_RETRY_DIR/restore-original-first-anchor-exact-r4-bounded2.py" first-input/restore-original-first-anchor-exact-r4-bounded2.py
printf '%s  %s\n' e47bd6d8f82f35925c3d36e94db9fd60cf9007a17fec215c5c8bbb5557156442 first-input/restore-original-first-anchor-exact-r4-bounded2.py | sha256sum -c -
printf '%s\n' 'R4 actual math source unchanged; patched only exact original physical transport max2 and bounded transient failures' | tee "$delivery/actual-r4-transport-safe-retry.log"

# Public accepted source-only generators: ordinary strict no native proof imports.
export LEAN_PATH='' LEAN_KERNEL_PATH='' LEAN_NUM_THREADS=1
# Restore only the prior exact standard pin table, not any previous proof run.
get "$raw/f0b3213c2e64d7192119f25475a0911adc86446d/$root/CI-REMOTE/u4-sharp-exact-capsule-data.tar.xz" fixed-base.tar.xz
printf '%s  fixed-base.tar.xz\n' '74a110762039a5e8835a6e8166e571cf9a9ebd4312777eb52825ac6e1f8151f1' | sha256sum -c -
tar -xJf fixed-base.tar.xz -C base-input ./standard-pins.tsv.gz
printf '%s  base-input/standard-pins.tsv.gz\n' '7a0513aab66fd233cc5a57ec0d7d633f76bb08a9328da842eb67066682a3b34c' | sha256sum -c -
# Original official Lean4.33.1 and Mathlib pin. No secrets and no private cache.
asset=lean-4.33.1-linux.tar.zst
get "https://github.com/leanprover/lean4/releases/download/v4.33.1/$asset" "$asset" 900
printf '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  %s\n' "$asset" | sha256sum -c -
runtime_digest="$(sha256sum "$asset"|cut -d' ' -f1)"
test "$runtime_digest" = '890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235'
printf 'ACTUAL_FIXED_RUNTIME_SHA256 %s\n' "$runtime_digest" | tee actual-runtime-sha.log
tar --zstd -xf "$asset" -C rt
export LEAN_FIXED_BIN="$work/rt/lean-4.33.1-linux/bin"
export PATH="$LEAN_FIXED_BIN:$PATH"
test -x "$LEAN_FIXED_BIN/leanchecker"
lean --version | grep -Fx 'Lean (version 4.33.1, x86_64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release)'
unset LEAN_PATH LEAN_KERNEL_PATH
# Original accepted R6 facet metadata preflight retained; exact original side facets still checked.
python3 first-input/preflight-exact-distinct-original-helper-facets.py | tee actual-known-original-helper-facet-preflight.log

# Small source-only strict gates before expensive original object restoration.
watch="$work/first-input/one-actual-remote-rss-bound.py"
export LEAN_PATH='' LEAN_KERNEL_PATH=''

git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import gzip,json; print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib; lake exe cache get "${front[@]}")
# Exact observed failure 816: inherited explicitly empty LEAN_PATH produces trailing colon.
# Query pinned Lake with both env vars UNSET; preserve every actual path's exact order.
STANDARD_LAKE_OUTPUT="$(cd mathlib && env -u LEAN_PATH -u LEAN_KERNEL_PATH lake env printenv LEAN_PATH)"
python3 - "$STANDARD_LAKE_OUTPUT" "$work/rt/lean-4.33.1-linux/lib/lean" <<'PURE_PATH_GUARD'
import pathlib,sys
s,r=sys.argv[1:];a=s.split(':');p=pathlib.Path(r)
assert p.is_absolute() and p.is_dir() and len(a)>=2 and all(x and pathlib.Path(x).is_absolute() for x in a),('unexpected blank/relative pinned-lake output',a)
assert a[-1]==r,('unexpected fixed runtime order',a[-1],r)
print('ACTUAL_FIXED_LAKE_UNSET_NO_EMPTY_COMPONENTS',len(a),'last fixed runtime exact',r,flush=True)
PURE_PATH_GUARD
STANDARD_LP="$STANDARD_LAKE_OUTPUT:$work/rt/lean-4.33.1-linux/lib/lean"
export STANDARD_LP
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3-bounded2.py standard
# SumFourSquares is an original U4-only raw, not in first anchor closure.
# The R1 exact extra-cache hash gate stopped before any native restore or math.
# Keep every mandatory 4873/29238 pin; actual header preflight rejects any
# unexpected first import of that U4-only raw.
printf '%s\n' 'R2: original U4-only SumFourSquares excluded from first-only restore; original archive retained; exact first raw-header guard mandatory.' > actual-additional-fixed-standard-facets.sha256

# Restore the exact current official and old accepted raw without any Lean recheck.
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3-bounded2.py restore
python3 - <<'FACETS'
import pathlib,json,hashlib
D=pathlib.Path('transport-r3');O=pathlib.Path('objects')
p=json.loads((D/'native-four-facets-original-custody-and-actual-restore-diagnostic.json').read_text())
h=lambda b:hashlib.sha256(b).hexdigest()
assert p['actual_old_native_module_count']==7739 and len(p['actual_old_native_side_facets'])==4
assert h((O/'H3ConjHelperSlim2135.olean').read_bytes())==p['actual_old_native_primary_raw']
for d in p['actual_old_native_side_facets']:
    assert d['module']=='H3ConjHelperSlim2135'
    n=d['name'];b=(D/n).read_bytes()
    assert len(b)==d['bytes'] and h(b)==d['sha256']
    with (O/n).open('xb') as f:f.write(b)
    assert h((O/n).read_bytes())==d['sha256']
    print('ORIGINAL NATIVE SIDE FACET EXACT',n,len(b),d['sha256'])
FACETS

df -k "$work"; grep -E '^Mem(Total|Available):' /proc/meminfo

# Actual restoration only: original external first archive parts, original old65
# fixed parents and exact current Eighth root donor. No old proof replay.
export H3_REVIEWED_MAX_NATIVE_REPLAY_DECLARATIONS=12000
export H3_REVIEWED_MAX_NATIVE_RAW_METADATA_BYTES=1300000000
python3 first-input/restore-original-first-anchor-exact-r4-bounded2.py | tee actual-original-first-anchor-restore.log
# Restore current accepted actual R6, never regenerate stages/carrier/root.
python3 "$draft/restore-actual-u1-r6-final-and-carrier-public-commit-dec28.py" "$work/R6-fresh-cold" | tee "$delivery/actual-restored-r6-nine-raw.log"
parent=NativeFiveAfterActualExternalWholeFirst133OnExactVerifiedCurrentNativeRootDec28
rootRaw="$work/R6-fresh-cold/derived/$parent.olean"
test "$(sha256sum "$rootRaw" | cut -d' ' -f1)" = 8b26a5c66cb298c4734d10bc22678633bfccaa47877e257e323fe95e955118e4
export H3_VERIFIED_REAL_PROVIDERS="$(cat R6-fresh-cold/DERIVED-PATH.txt):$(realpath objects):$(cat external-first-anchor-path.txt):$STANDARD_LP"
watch="$work/first-input/one-actual-remote-rss-bound.py"

# Layer only the actually accepted exact U2 LLR two-raw module chain above R6.
python3 "$draft/restore-actual-u2-r6-LLR-final-and-selected-public-commit-dec29.py" "$work/R6-fresh-cold" "$work/U2-current-fresh-cold" | tee "$delivery/actual-current-U2-two-cold-raw.log"
export H3_VERIFIED_REAL_PROVIDERS="$(cat "$work/U2-current-fresh-cold/DERIVED-PATH.txt"):$(realpath "$work/objects"):$(cat "$work/external-first-anchor-path.txt"):$STANDARD_LP"
export LEAN_PATH="$H3_VERIFIED_REAL_PROVIDERS" LEAN_KERNEL_PATH="$H3_VERIFIED_REAL_PROVIDERS" LEAN_NUM_THREADS=1
# Caller runs the narrow new I/W/FA stock kernel transactions serially.
# There is intentionally no previously accepted p0 stock replay here.

# Two actually verified I/W29 and FA931 additional native roots only. No
# previous p0 / I/W / FA stock generation, no original supplier replay.
python3 "$draft/restore-actual-IW29-FA931-two-new-native-roots-public-commit-dec29.py" "$work/U2-current-fresh-cold" "$work/IW-FA-current-fresh-cold" | tee "$delivery/actual-latest-IW-FA-two-cold-raw.log"
export H3_VERIFIED_REAL_PROVIDERS="$(cat "$work/IW-FA-current-fresh-cold/DERIVED-PATH.txt"):$(realpath "$work/objects"):$(cat "$work/external-first-anchor-path.txt"):$STANDARD_LP"
export LEAN_PATH="$H3_VERIFIED_REAL_PROVIDERS" LEAN_KERNEL_PATH="$H3_VERIFIED_REAL_PROVIDERS" LEAN_NUM_THREADS=1
