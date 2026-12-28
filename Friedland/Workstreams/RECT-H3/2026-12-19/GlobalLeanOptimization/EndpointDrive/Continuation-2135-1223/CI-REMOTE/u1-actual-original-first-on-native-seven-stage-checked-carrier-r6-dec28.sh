#!/usr/bin/env bash
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${CAPSULE_ID:?}" "${CAPSULE_COMMIT:?}" "${CAPSULE_PATH:?}" "${CAPSULE_SHA:?}" "${RUNNER_TEMP:?}"
[[ "$CAPSULE_COMMIT" =~ ^[0-9a-f]{40}$ && "$CAPSULE_SHA" =~ ^[0-9a-f]{64}$ ]]
test "$(sha256sum "$(readlink -f "$0")" | cut -d' ' -f1)" = "$CAPSULE_SHA"
root='Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive/Continuation-2135-1223'
test "$CAPSULE_PATH" = "$root/CI-REMOTE/u1-actual-original-first-on-native-seven-stage-checked-carrier-r6-dec28.sh"
work=$(mktemp -d "$RUNNER_TEMP/h3-u1-exact-first-native-reverse.XXXXXXXX")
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

# Input source receipt file pinned by the reviewed script, no private access.
mkdir first-input
get "$raw/45133e989cefe3fac8a03202d6dfb125a368b51a/$root/CI-REMOTE/u1-original-first-direct-pre-eighth-joint-r4-inputs-dec28.tar.xz" first-input.tar.xz 300
printf '%s  first-input.tar.xz\n' 'cadc78ab2fb8fe88e19b20f1dc1472fb0b7a5733adca6944022b3e67615b2ae6' | sha256sum -c -
tar -xJf first-input.tar.xz -C first-input
(cd first-input;sha256sum -c SHA256SUMS)
mkdir r5-input
get "$raw/cf5e3f432b9d76ab256f5505d9f0ec6a2903c62c/$root/CI-REMOTE/u1-original-native-seven-stage-checked-carrier-r5-inputs-dec28.tar.xz" r5-input.tar.xz 180
printf '%s  r5-input.tar.xz\n' 'b1c72d1e7b84946865b56f47fad682dbf2c8ad2344934c6e73dd66de936c827a' | sha256sum -c -
tar -xJf r5-input.tar.xz -C r5-input
(cd r5-input;sha256sum -c SHA256SUMS)
mkdir r6-input
get "$raw/$CAPSULE_COMMIT/$root/CI-REMOTE/u1-r6-actual-carrier-exact-header-collapse-and-prior-strict-receipts-dec28.tar.xz" r6-input.tar.xz 180
printf '%s  r6-input.tar.xz\n' '1a13300fb631cdc53906913a0d976750e1cee609982717f821f07ceccf4e6dea' | sha256sum -c -
tar -xJf r6-input.tar.xz -C r6-input
(cd r6-input;sha256sum -c SHA256SUMS)
# Actual completed preflight; old tiny carrier tests must not be replayed.
grep -F $'\ttheorem\ttheorem\tfalse\ttrue\ttrue\ttrue' r5-input/actual-three-theorem-type-levels-04.log
grep -F $'\ttheorem\ttheorem\tfalse\ttrue\ttrue\ttrue' r5-input/actual-three-theorem-type-levels-06.log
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
# Reuse ACTUAL R5 ordinary strict for 3 unchanged exact source files.
# R5 prior stock+raw passed but independent K not started and raw unreturned.
python3 r6-input/restore-r5-exact-pure-source-strict-receipts-no-rerun.py
# R2 stopped on one exact original differing server facet BEFORE mathematics.
# Both complete original sets remain separate. Verify hashes AND actual private
# ConstantInfo equality with stock metadata reading before huge native retrieval.
python3 first-input/preflight-exact-distinct-original-helper-facets.py | tee actual-known-original-helper-facet-preflight.log
python3 first-input/one-actual-remote-rss-bound.py 850000000 35 actual-known-original-helper-private-constantinfo.log \
  "$LEAN_FIXED_BIN/lean" -j1 -M700 --run first-input/CompareTwoActualOriginalHelperFacetPrivateConstantsDec28.lean \
  "$(realpath first-input/helper-preflight-external65/H3ConjHelperSlim2135.olean)" \
  "$(realpath first-input/helper-preflight-native-p61/H3ConjHelperSlim2135.olean)"
grep -F 'ACTUAL_ORIGINAL_EXTERNAL65_AND_NATIVE_P61_FACETS_DISTINCT_SERVER_BUT_COMPLETE_PRIVATE_KERNEL_CONSTANTINFO_EXACT_EQUAL 1 NO_IMPORT_OR_PROOF_REPLAY' actual-known-original-helper-private-constantinfo.log

git init -q mathlib
git -C mathlib remote add origin https://github.com/leanprover-community/mathlib4.git
git -C mathlib fetch --no-tags --depth=1 origin 0df444a360eaa60ab8c11dca51a86af692955474
git -C mathlib checkout -q --detach FETCH_HEAD
test "$(git -C mathlib rev-parse HEAD)" = 0df444a360eaa60ab8c11dca51a86af692955474
(cd mathlib; printf '%s\n' '3aac669c7a910ec2389f4e4f921b605adf6ebf2d1e0c9b9cd0be4d33f3f5db71  lean-toolchain' '1009a101f52a9d5d8ca57666f0256bae91abdb693e0f27b5a4622cffcc38cf03  lake-manifest.json' | sha256sum -c -)
mapfile -t front < <(python3 -c 'import gzip,json; print("\n".join(json.load(gzip.open("input/exact-native-provider-plan.json.gz"))["standard_frontier"]))')
test "${#front[@]}" = 18
(cd mathlib; lake exe cache get "${front[@]}")
export STANDARD_LP="$(cd mathlib && lake env printenv LEAN_PATH):$work/rt/lean-4.33.1-linux/lib/lean"
test -n "$STANDARD_LP"
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py standard
# SumFourSquares is an original U4-only raw, not in first anchor closure.
# The R1 exact extra-cache hash gate stopped before any native restore or math.
# Keep every mandatory 4873/29238 pin; actual header preflight rejects any
# unexpected first import of that U4-only raw.
printf '%s\n' 'R2: original U4-only SumFourSquares excluded from first-only restore; original archive retained; exact first raw-header guard mandatory.' > actual-additional-fixed-standard-facets.sha256

# Restore the exact current official and old accepted raw without any Lean recheck.
python3 transport-r3/restore-and-verify-actual-native-six-eighth-r3.py restore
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
python3 first-input/restore-original-first-anchor-exact-r4.py | tee actual-original-first-anchor-restore.log
# Original R4 actual raw census saved all 51 exact duplicate rows; no
# expensive declaration census repeat. Exact original physical restoration is
# independently hash-checked. Only actual neutral header and changed 7 stages.
export H3_DO_OPTIONAL_ORIGINAL_AB_CAPS=0
export H3_ACCEPTED_PURE_ORIGINAL_AB_CAP_MODULE=H3ExactNativeCapProofAlgebraDec28
python3 r5-input/prepare-actual-carrier-three-external-raw-paths-and-pin-audit.py | tee actual-carrier-original-three-source-map.log
python3 r6-input/check-actual-carrier-and-original-joint-import-headers-r6.py before | tee actual-carrier-header-before-math.log
NEUTRAL_ORIGINAL_PATH="$(realpath objects):$(cat external-first-anchor-path.txt):$STANDARD_LP"
export H3_VERIFIED_JOINT_ORIGINAL_FIRST_PATH="$NEUTRAL_ORIGINAL_PATH"
export LEAN_PATH='' LEAN_KERNEL_PATH='' LEAN_NUM_THREADS=1
mkdir actual-carrier-derived carrier-result
awk '/^MemAvailable:/{ok=($2>=14500000)} END{exit !ok}' /proc/meminfo
python3 first-input/one-actual-remote-rss-bound.py 13500000000 1200 carrier-result/actual-native-carrier-stock-doCheck.log \
 "$LEAN_FIXED_BIN/lean" -j1 -M12800 -DwarningAsError=true -Ddebug.skipKernelTC=false --run r5-input/H3SevenOriginalNativeStagesActualCheckedCarrierDec28.lean \
 "$(realpath objects)" "$(realpath carrier-exact-external-raw)" "$(realpath actual-carrier-derived)" "$(realpath r5-input/exact-native-carrier-import-roots.txt)" "$(realpath r5-input/exact-native-seven-stage-names.txt)" "$(realpath r5-input/exact-native-original-seven-stage-collision-rows.tsv)"
grep -F 'ACTUAL_STOCK_CHECKED_NATIVE_CARRIER_3449_RETAINED_6_ORIGINAL_PROOF_BODY_AUDIT_51_DUPLICATES_7_EMPTY_TRANSPORT_SHIMS_READY_FOR_FRESH_INDEPENDENT_K' carrier-result/actual-native-carrier-stock-doCheck.log
grep -F 'ACTUAL_TRANSITIVE_CHANGED_NATIVE_CARRIER_STD3' carrier-result/actual-native-carrier-stock-doCheck.log
# Raw saved transport roundtrip exact complete ConstantInfo, no heavy source proof imports.
python3 first-input/one-actual-remote-rss-bound.py 3500000000 120 carrier-result/actual-carrier-full-saved-metadata.log \
 "$LEAN_FIXED_BIN/lean" -j1 -M3000 -DwarningAsError=true -Ddebug.skipKernelTC=false --run r5-input/AuditSavedNativeCarrierAllRetainedBodiesAndSevenEmptyShimsMetadataOnlyDec28.lean \
 "$(realpath objects)" "$(realpath carrier-exact-external-raw)" "$(realpath actual-carrier-derived)" "$(realpath r5-input/exact-native-carrier-import-roots.txt)" "$(realpath r5-input/exact-native-seven-stage-names.txt)" "$(realpath r5-input/exact-native-original-seven-stage-collision-rows.tsv)"
grep -F 'ACTUAL_SAVED_CARRIER_ALL_3449_ORIGINAL_FULL_METADATA_IDENTICAL_6_ORIGINAL_PROOF_BODIES_EXACT_51_DROPPED_7_EMPTY_SHIM_FIELDS_COMPLETE_NO_NEW_PROOF_REPLAY' carrier-result/actual-carrier-full-saved-metadata.log
python3 r6-input/check-actual-carrier-and-original-joint-import-headers-r6.py carrier | tee carrier-result/actual-carrier-raw-only-header.log
export H3_VERIFIED_JOINT_ORIGINAL_FIRST_PATH="$(realpath actual-carrier-derived):$NEUTRAL_ORIGINAL_PATH"
export LEAN_PATH="$H3_VERIFIED_JOINT_ORIGINAL_FIRST_PATH" LEAN_KERNEL_PATH="$H3_VERIFIED_JOINT_ORIGINAL_FIRST_PATH"
awk '/^MemAvailable:/{ok=($2>=14500000)} END{exit !ok}' /proc/meminfo
python3 first-input/one-actual-remote-rss-bound.py 13500000000 1200 carrier-result/actual-native-carrier-independent-K.log "$LEAN_FIXED_BIN/leanchecker" -v H3SevenOriginalNativeStagesActualCheckedCarrierDec28
grep -Fx 'replaying H3SevenOriginalNativeStagesActualCheckedCarrierDec28' carrier-result/actual-native-carrier-independent-K.log
if grep -Eiq 'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception' carrier-result/actual-native-carrier-independent-K.log;then exit 1;fi
# Accepted carrier is a new isolated transport only; original 7 stage raw
# files remain fixed. All 7 shims have zero declarations/extension fields.
cp actual-carrier-derived/*.olean carrier-result/
cp r5-input/*.lean r5-input/*.py r5-input/*.json r5-input/*.txt r5-input/*.tsv r5-input/H3-U1-Exact-Three-Theorem-Types-And-Stock-Checked-Carrier-Preflight-Dec28.tar.xz carrier-result/
cp source-strict/*.log source-strict/*.metrics.json carrier-result/
cp r6-input/check-actual-carrier-and-original-joint-import-headers-r6.py r6-input/restore-r5-exact-pure-source-strict-receipts-no-rerun.py r6-input/ACTUAL-R5-DIAGNOSTIC.json r6-input/ACTUAL-R6-GRAPH-ONLY-CORRECTION.txt r6-input/H3-U1-R5-Actual-Stock-Carrier-3449-6-Proof-Audits-Std3-Saved-Raw-Pass-Header-Guard-Independent-K-Unstarted-Dec28.tar.xz carrier-result/
cp actual-carrier-neutral-header-preflight.json actual-carrier-three-original-external-source-map.json actual-carrier-and-all-seven-raw-shims-only.json actual-eighth-known-three-overlap.json actual-carrier-original-three-source-map.log actual-carrier-header-before-math.log carrier-result/
cp first-input/restore-original-first-anchor-exact-r4.py first-input/actual-first-parent-original-import-module-plan.json first-input/legacy-old65-original-public-parts.json first-input/actual-48-original-immutable-blobs-manifest.json first-input/eighth-selected-pins.json first-input/OLD-EXTERNAL.tsv first-input/routes65.tsv first-input/exact-external-cap-related-donor-plan.json carrier-result/
cp actual-original-first-anchor-restore.log external-original-exact-source-map.tsv native-original-provider-table.tsv actual-additional-fixed-standard-facets.sha256 actual-runtime-sha.log carrier-result/
printf '%s\n' 'KEEP ALL SEVEN ORIGINAL NATIVE STAGE RAW. Put ONLY the eight derived .olean objects from this archive in a separate directory before original native and exact external search paths. Original Stage08 and downstream modules remain unchanged. Carrier is independently checked; no H3Exact official-root proof acceptance by this transport alone.' > carrier-result/DERIVED-TRANSPORT-RESTORATION.txt
python3 - <<'CARRIER_RECEIPT'
import hashlib,json,pathlib,os
D=pathlib.Path('carrier-result');p=D/'H3SevenOriginalNativeStagesActualCheckedCarrierDec28.olean'
h=hashlib.file_digest(p.open('rb'),'sha256').hexdigest();header=json.loads((D/'actual-carrier-and-all-seven-raw-shims-only.json').read_text());assert header['actual_carrier_sha256']==h
r={'kind':'actual checked native carrier only, not an official first closure','module':p.stem,'actual_carrier_sha256':h,'actual_carrier_bytes':p.stat().st_size,'actual_raw_retained_original_declarations':3449,'actual_original_proof_body_audit_aliases':6,'actual_dropped_original_duplicates':51,'actual_derived_empty_shims':7,'actual_shim_hashes':header['actual_shim_hashes'],'generator_ordinary_strict':True,'stock_doCheck_true':True,'actual_saved_raw_all_retained_original_full_metadata_and_6_original_proof_bodies_exact':True,'actual_seven_empty_shim_all_metadata_verified':True,'standard_three_axioms_only':True,'independent_leanchecker_actual_exit0':True,'official_first_only_closed':False,'original_native_stage_raw_unchanged':True,'original_native_FA_replay':False,'actual_preflight_sha256':'7a93fcac9c8a145ebbe67abf0655afbd1013286c94354dddf253ec7ce724daa1','actual_previous_R5_stock_pass_indK_unstarted_raw_unreturned_recovery_only':True,'actual_R5_exact_pure_strict_reused':True,'actual_previous_R5_diagnostic_sha256':'6dea6c8171c821272a809c4b6a385bc5ee04e3f492c18a1dd824d08bb1e1e99e','capsule_commit':os.environ['CAPSULE_COMMIT']}
(D/'carrier-receipt.json').write_text(json.dumps(r,indent=2)+'\n');print('ACTUAL_CHECKED_CARRIER_ONLY_ACCEPTED_NOT_OFFICIAL_U1_CLOSURE',h,p.stat().st_size,flush=True)
CARRIER_RECEIPT
(cd carrier-result;find . -maxdepth 1 -type f ! -name SHA256SUMS -print0|sort -z|xargs -0 sha256sum > SHA256SUMS;sha256sum -c SHA256SUMS)
carrierArchive="$work/H3-Actual-Native-Seven-Stage-3449-Exact-Checked-Carrier-Only-Dec28.tar.xz"
tar -cJf "$carrierArchive" -C carrier-result .
test "$(wc -c < "$carrierArchive")" -le 134217728
# Durable recovery path for actual carrier only if final proof later fails.
echo "$work" > "$RUNNER_TEMP/h3-u1-actual-first-reverse-result-dir.txt"
printf 'ACTUAL_ACCEPTED_U1_CARRIER_ONLY_RETURN %s %s %s\n' "$(basename "$carrierArchive")" "$(wc -c < "$carrierArchive")" "$(sha256sum "$carrierArchive"|cut -d' ' -f1)"
python3 - "$carrierArchive" <<'ARTIFACT_INDEX'
import sys,pathlib,hashlib,json
p=pathlib.Path(sys.argv[1]);a={'kind':'actual checked carrier only, not an official root','archive':str(p),'bytes':p.stat().st_size,'sha256':hashlib.file_digest(p.open('rb'),'sha256').hexdigest()}
assert 0<a['bytes']<=134217728
(p.parent/'ACTUAL_ACCEPTED_ARTIFACT_INDEX.json').write_text(json.dumps(a,indent=2)+'\n')
ARTIFACT_INDEX

# Always return compact exact accepted evidence independently of archive
# transport or GitHub artifact service. This is not a substitute for raw custody.
mkdir carrier-small-receipt
cp carrier-result/carrier-receipt.json carrier-result/actual-native-carrier-stock-doCheck.log carrier-result/actual-native-carrier-stock-doCheck.log.metrics.json carrier-result/actual-native-carrier-independent-K.log carrier-result/actual-native-carrier-independent-K.log.metrics.json carrier-result/actual-carrier-full-saved-metadata.log carrier-result/actual-carrier-full-saved-metadata.log.metrics.json carrier-result/actual-carrier-and-all-seven-raw-shims-only.json carrier-result/actual-carrier-neutral-header-preflight.json carrier-result/exact-native-seven-stage-carrier-plan.json carrier-result/actual-carrier-three-original-external-source-map.json carrier-result/actual-runtime-sha.log carrier-result/SHA256SUMS carrier-small-receipt/
cp ACTUAL_ACCEPTED_ARTIFACT_INDEX.json carrier-small-receipt/
(cd carrier-small-receipt;find . -maxdepth 1 -type f ! -name RECEIPT-SHA256SUMS -print0|sort -z|xargs -0 sha256sum > RECEIPT-SHA256SUMS)
small="$work/H3-Actual-Checked-Native-Carrier-Only-Small-Receipt-Dec28.tar.xz";tar -cJf "$small" -C carrier-small-receipt .
if [[ "$(wc -c < "$small")" -le 1048576 ]];then
  printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$small")" "$(wc -c < "$small")" "$(sha256sum "$small"|cut -d' ' -f1)"
  base64 -w3000 "$small" | sed 's/^/H3_ARTIFACT_CHUNK /';printf '\nH3_ARTIFACT_END %s\n' "$(sha256sum "$small"|cut -d' ' -f1)"
fi
# Carrier raw is now actually independently checked and already indexed
# for durable custody. Only AFTER that does the corrected exact final header
# DAG compare actual old vs derived. A final graph failure must not lose carrier.
python3 r6-input/check-actual-carrier-and-original-joint-import-headers-r6.py after | tee actual-carrier-final-header-graph-r6.log
# No new native math or replay of Stage01..07 after this point. Original Stage08
# and downstream current root consume the actual checked new transport shims.
export LEAN_PATH='' LEAN_KERNEL_PATH='' LEAN_NUM_THREADS=1
parent=NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28
module=NativeFiveAfterActualExternalWholeFirst133OnExactVerifiedCurrentNativeRootDec28
generator=r5-input/DirectOriginalFirstOnActualCheckedSevenStageShimsExactLiteralReapplicationDec28R5.lean
original=first-only-original-donors/Root133.olean
selected=first-only-original-donors/NativeSelectedExactEighthScopeOnOriginalNativeSixRecoveryDec28.olean
literal=first-input/$parent.olean
mkdir actual-result
# Actual accepted carrier objects and receipt copied, not regenerated.
cp carrier-result/* actual-result/
# Final archive has its own manifest; no overwriting carrier-original SHA ledger.
mv actual-result/SHA256SUMS actual-result/CARRIER-ORIGINAL-SHA256SUMS
cp actual-carrier-and-shim-final-header.json actual-carrier-final-header-graph-r6.log actual-result/
awk '/^MemAvailable:/{ok=($2>=14500000)} END{exit !ok}' /proc/meminfo
python3 first-input/one-actual-remote-rss-bound.py 13500000000 1800 actual-result/stock-doCheck-and-exact-type-axioms.log \
  "$LEAN_FIXED_BIN/lean" -j1 -M12800 --run "$generator" "$(realpath "$selected")" "$(realpath "$literal")" "$(realpath "$original")" "$(realpath actual-result)/$module.olean"
grep -F 'ACTUAL_TEMPORARY_PRE_EIGHTH_BASELINE_EXACT_ORIGINAL_JOINT_KERNEL_IMPORT_DONE_NO_NATIVE_FA_REPLAY' actual-result/stock-doCheck-and-exact-type-axioms.log
grep -F 'ACTUAL_CURRENT_ORIGINAL_EIGHTH_LITERAL_EIGHT_DECLARATIONS_TYPE_BODY_EXACT_REAPPLIED_ON_PRE_EIGHTH_NATIVE_BASELINE' actual-result/stock-doCheck-and-exact-type-axioms.log
# This is the actual selected native plus original first proof, checked by stock
# kernel. No ordinary frontend claim for a generated kernel-only output.
grep -F 'ACTUAL_NATIVE_FIRST_ONLY_AUDIT_ORIGINAL_TYPE_BODY_OTHER_FIVE_EXACT' actual-result/stock-doCheck-and-exact-type-axioms.log
grep -F 'ACTUAL_TRANSITIVE_FIVE_ROOT_STD3' actual-result/stock-doCheck-and-exact-type-axioms.log
result_parent="$(cat actual-result/$module.olean.actual-parent.txt)"
test "$result_parent" = NativeSixAfterTheExactOriginalEighthGapOnCurrentFourthAndOtherFiveIdenticalDec28
if [[ "$result_parent" == NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28 ]];then
  grep -F 'ACTUAL_CAP_A949_B5618_NATIVE_INFINITE_AND_FC_EXPR_UNCHANGED' actual-result/stock-doCheck-and-exact-type-axioms.log
fi
# Actual saved raw re-read with no native/external anchor import.
export LEAN_PATH='' LEAN_KERNEL_PATH=''
python3 first-input/one-actual-remote-rss-bound.py 3500000000 120 actual-result/saved-raw-exact-type-body.log   "$LEAN_FIXED_BIN/lean" -j1 -M3000 --run first-input/AuditOriginalFirstAndNativeExactFiveSlotsFromSavedRawDec28.lean "$(realpath actual-result/$module.olean)" "$(realpath "$original")" "$(realpath first-input/$parent.olean)" "$result_parent"
grep -F 'ACTUAL_SAVED_RAW_EXACT_FIRST_BODY_EIGHTH_BODY_ALL_OTHER_FIVE_LITERAL_SLOTS_PARENT' actual-result/saved-raw-exact-type-body.log
# Independent Lean checker fresh process: one independent original anchor import,
# ALL selected original native + optional cap + external first + new five proof
# are in this same generated kernel module and actually replayed here.
export LEAN_PATH="$(realpath actual-result):$H3_VERIFIED_JOINT_ORIGINAL_FIRST_PATH"
export LEAN_KERNEL_PATH="$LEAN_PATH"
awk '/^MemAvailable:/{ok=($2>=14500000)} END{exit !ok}' /proc/meminfo
python3 first-input/one-actual-remote-rss-bound.py 13500000000 1800 actual-result/independent-leanchecker.log "$LEAN_FIXED_BIN/leanchecker" -v "$module"
grep -Fx "replaying $module" actual-result/independent-leanchecker.log
if grep -Eiq 'sorryAx|Lean.ofReduceBool|error:|panic:|memory exception' actual-result/independent-leanchecker.log; then exit 1; fi
cp "$generator" first-input/CompareOriginalJointDuplicateConstantInfoMetadataOnlyDec28.lean first-input/AuditOriginalFirstAndNativeExactFiveSlotsFromSavedRawDec28.lean first-input/ReadOneOriginalNativeMetadataOnlyDec28.lean actual-result/
cp first-input/restore-original-first-anchor-exact-r4.py first-input/prepare-pre-eighth-direct-joint-census.py first-input/one-actual-remote-rss-bound.py first-input/actual-first-parent-original-import-module-plan.json first-input/legacy-old65-original-public-parts.json first-input/actual-48-original-immutable-blobs-manifest.json first-input/eighth-selected-pins.json first-input/OLD-EXTERNAL.tsv first-input/routes65.tsv first-input/exact-external-cap-related-donor-plan.json actual-result/
cp first-input/actual-known-two-original-facet-sha.json first-input/CompareTwoActualOriginalHelperFacetPrivateConstantsDec28.lean first-input/preflight-exact-distinct-original-helper-facets.py actual-known-original-helper-facet-preflight.log actual-known-original-helper-private-constantinfo.log actual-result/
cp actual-original-first-anchor-restore.log r5-input/actual-pre-eighth-direct-joint-census.json external-original-exact-source-map.tsv native-original-provider-table.tsv actual-additional-fixed-standard-facets.sha256 actual-result/
python3 - <<'PYRESULT'
import hashlib,json,pathlib,os
D=pathlib.Path('actual-result');module='NativeFiveAfterActualExternalWholeFirst133OnExactVerifiedCurrentNativeRootDec28';p=D/(module+'.olean');h=hashlib.file_digest(p.open('rb'),'sha256').hexdigest();parent=(D/(module+'.olean.actual-parent.txt')).read_text().strip()
x={'module':module,'actual_raw_sha256':h,'actual_raw_bytes':p.stat().st_size,'actual_parent':parent,'generator_ordinary_strict':True,'ordinary_final_frontend':False,'stock_doCheck_true':True,'actual_saved_raw_exact_type_body_and_five_unchanged':True,'standard_three_axioms_only':True,'independent_leanchecker_actual_exit0':True,'official_first_only_closed':True,'optional_new_caps':parent=='NativeSixAfterExactOriginalA949B5618AndTheVerifiedEighthOnTheSameRootDec28','old_first_proof_recomputed':False,'temporary_native_baseline_import_only':True,'actual_current_eighth_literal_type_body_preserved':True,'native_FA_proof_replay':False,'foreign_Root133_imported':False,'actual_checked_native_carrier_sha256':json.loads((D/'carrier-receipt.json').read_text())['actual_carrier_sha256'],'actual_carrier_retained_3449_and_independent_K':True,'actual_seven_empty_shims_verified':True,'actual_final_header_DAG_old_minus_only_intentional_stage_collapse_plus_carrier':True,'original_public_parent_commit':'0dea14bd45753637940568e325559924c68e810b','capsule_commit':os.environ['CAPSULE_COMMIT']}
(D/'receipt.json').write_text(json.dumps(x,indent=2)+'\n');print('ACTUAL_FIRST_ONLY_KERNEL_COMPLETE',module,parent,h,p.stat().st_size,flush=True)
PYRESULT
(cd actual-result; find . -maxdepth 1 -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS;sha256sum -c SHA256SUMS)
archive="$work/H3-Actual-Original-First133-And-The-Exact-Verified-Native-Five-Remaining-Dec28.tar.xz"
tar -cJf "$archive" -C actual-result .
sha256sum "$archive"
test "$(wc -c < "$archive")" -le 134217728
python3 - "$archive" <<'ARTIFACT_INDEX'
import sys,pathlib,hashlib,json
p=pathlib.Path(sys.argv[1]);a={'kind':'actual final first-only root and independently checked carrier','archive':str(p),'bytes':p.stat().st_size,'sha256':hashlib.file_digest(p.open('rb'),'sha256').hexdigest()}
assert 0<a['bytes']<=134217728
(p.parent/'ACTUAL_ACCEPTED_ARTIFACT_INDEX.json').write_text(json.dumps(a,indent=2)+'\n')
ARTIFACT_INDEX
printf "%s\n" "actual-final-ready" > "$work/ACTUAL_FINAL_READY"
# Only the publisher step ever receives a Git write credential. This math
# step returns the exact local archive pointer+hash; root retrieves small logs.
echo "$work" > "$RUNNER_TEMP/h3-u1-actual-first-reverse-result-dir.txt"
printf 'ACTUAL_ACCEPTED_U1_RETURN %s %s %s\n' "$(basename "$archive")" "$(wc -c < "$archive")" "$(sha256sum "$archive"|cut -d' ' -f1)"
mkdir final-small-receipt
cp actual-result/receipt.json actual-result/carrier-receipt.json actual-result/stock-doCheck-and-exact-type-axioms.log actual-result/stock-doCheck-and-exact-type-axioms.log.metrics.json actual-result/independent-leanchecker.log actual-result/independent-leanchecker.log.metrics.json actual-result/saved-raw-exact-type-body.log actual-result/saved-raw-exact-type-body.log.metrics.json actual-result/SHA256SUMS actual-result/actual-carrier-and-shim-final-header.json actual-result/actual-runtime-sha.log ACTUAL_ACCEPTED_ARTIFACT_INDEX.json final-small-receipt/
(cd final-small-receipt;find . -maxdepth 1 -type f ! -name RECEIPT-SHA256SUMS -print0|sort -z|xargs -0 sha256sum > RECEIPT-SHA256SUMS)
small="$work/H3-Actual-Native-Five-After-First133-Small-Exact-Receipt-Dec28.tar.xz";tar -cJf "$small" -C final-small-receipt .
if [[ "$(wc -c < "$small")" -le 1048576 ]];then
  printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$small")" "$(wc -c < "$small")" "$(sha256sum "$small"|cut -d' ' -f1)"
  base64 -w3000 "$small" | sed 's/^/H3_ARTIFACT_CHUNK /';printf '\nH3_ARTIFACT_END %s\n' "$(sha256sum "$small"|cut -d' ' -f1)"
fi

if [[ "$(wc -c < "$archive")" -le 1048576 ]];then
  printf 'H3_ARTIFACT_BEGIN %s %s %s\n' "$(basename "$archive")" "$(wc -c < "$archive")" "$(sha256sum "$archive"|cut -d' ' -f1)"
  base64 -w3000 "$archive" | sed 's/^/H3_ARTIFACT_CHUNK /';printf '\nH3_ARTIFACT_END %s\n' "$(sha256sum "$archive"|cut -d' ' -f1)"
fi
