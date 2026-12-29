#!/usr/bin/env bash
# One future root adoption. No trigger, no Git mutation, no intermediate proof/root execution.
set -euo pipefail
umask 077
unset GH_TOKEN GITHUB_TOKEN
: "${H3_U4_APPROVED_NATIVE_SLOT:?}" "${H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK:?}" "${H3_REVIEWED_GENERIC_DONOR_RUNNER_SHA:?}" "${H3_WORK_NEW:?}"
: "${H3_REAL_PRIOR_SPEC:?}" "${H3_REAL_PRIOR_SPEC_SHA:?}" "${H3_REAL_PRIOR_RECEIPT:?}" "${H3_REAL_PRIOR_RAW:?}" "${H3_A9_RAW:?}"
: "${H3_VERIFIED_REAL_PROVIDERS:?}" "${LEAN_FIXED_BIN:?}" "${H3_WATCH:?}" "${H3_WATCH_SHA:?}"
test "$H3_U4_APPROVED_NATIVE_SLOT" = reviewed-exact-strongest-U4-original-donor-only-latest-six-LR
: "${H3_APPROVED_RAW_CHAIN_SPEC:?}" "${H3_APPROVED_RAW_CHAIN_SPEC_SHA:?}" "${H3_APPROVED_FINAL_DONOR_SPEC:?}" "${H3_APPROVED_FINAL_DONOR_SPEC_SHA:?}" "${H3_APPROVED_DONOR_SOURCE_DIR:?}"
printf '%s  %s\n' "$H3_APPROVED_RAW_CHAIN_SPEC_SHA" "$H3_APPROVED_RAW_CHAIN_SPEC" "$H3_APPROVED_FINAL_DONOR_SPEC_SHA" "$H3_APPROVED_FINAL_DONOR_SPEC" | sha256sum -c -
ME="$(cd "$(dirname "$0")";pwd)"
printf '%s  %s\n' "$H3_REVIEWED_GENERIC_DONOR_RUNNER_SHA" "$H3_REVIEWED_GENERIC_DONOR_RUNNER_PACK" "$H3_WATCH_SHA" "$H3_WATCH" | sha256sum -c -
(cd "$ME";sha256sum -c SHA256SUMS)
W="$(realpath -m "$H3_WORK_NEW")";test ! -e "$W";mkdir -m700 "$W";mkdir "$W/core" "$W/final" "$W/logs"
meta="$W/logs";core="$W/core"
free_gate(){ awk '/^MemAvailable:/{ok=($2>=14500000)}END{exit !ok}' /proc/meminfo; }
# Prior source-only archives exact separate from native math. No proof objects recompiled.
python3 "$ME/RestorePriorSourcePacksExactlyOnce_388b_56ef.py" "$W/provenance" | tee "$meta/immutable-source-retrieval.log"
B="$W/provenance/src438";V="$W/provenance/src466";L="$W/provenance/src559"
anchor="$B/dynamic-latest-parent-source-only/ACTUAL-BASELINE-A9-PRIOR-ACCEPTED-RECEIPT.json"
python3 "$ME/VerifyActualNativeCurrentLLRParentEvidenceOnly.py" "$H3_REAL_PRIOR_SPEC" "$H3_REAL_PRIOR_SPEC_SHA" "$H3_REAL_PRIOR_RECEIPT" "$H3_REAL_PRIOR_RAW" "$H3_A9_RAW" "$anchor" > "$meta/approved-parent.tsv"
IFS=$'\t' read -r parent priorSha count < "$meta/approved-parent.tsv"
test -n "$parent" && test -n "$priorSha" && test -n "$count"
printf '%s  %s\n' '789e14e54b3c6b8310ea2663b37f263f4e8ff0a58c753c9fb429911431857302' "$W/provenance/StockSelectExactOriginalRange117ReachedDeclarationsOnlyDec29.olean" | sha256sum -c -
# Actual accepted source-only strict for the one explicit semantic selector + import-only generator.
: "${H3_ONE_PHASE28_SEMANTIC_CORE_SOURCE_DIR:?}" "${H3_ONE_PHASE28_SEMANTIC_CORE_PACK:?}"
printf '%s  %s\n' '704c8f5f7c61ad3d5c27e25ef7d8917f8f44ff7f21e1e06ea9cfff42f2963c1d' "$H3_ONE_PHASE28_SEMANTIC_CORE_PACK" | sha256sum -c -
S28="$H3_ONE_PHASE28_SEMANTIC_CORE_SOURCE_DIR"
(cd "$S28";sha256sum -c --quiet SHA256SUMS)
printf '%s  %s\n' 'e3c96bf3ddcd6fca914ed387a1b6d1c85ffc3752204d1084670e88e2911745e1' "$S28/ACTUAL-ONE-SEMANTIC-THEOREM-NEW-CORE-STRICT-RECEIPT.json" | sha256sum -c -
python3 - "$S28" <<'PYCORE'
import sys,pathlib,json,hashlib
p=pathlib.Path(sys.argv[1]);H=lambda f:hashlib.sha256(f.read_bytes()).hexdigest();q=json.load(open(p/'ACTUAL-ONE-SEMANTIC-THEOREM-NEW-CORE-STRICT-RECEIPT.json'))
assert q['one_semantic_theorem']=='RectangularH3.H3Split28.common_phase' and q['no_other_name_semantic_replacement'] and q['actual_full_ci_bodies_differ'] and q['actual_type_lean_expr_eqv_levels_and_type_dependency_names_same']
assert q['actual_native_raw_sha256']=='0b845f525d2eea5b7a3153ea9322e321be9024a8f8046948a0a331b34820f2ba' and q['foreign_original_raw_sha256']=='e37eeaccdeda0f4cba3d04f998be42395fbabb7ac0a86e7660034f7b50a6cddf'
for label,n,src,o,log in [('selector','StockSelectExactOriginalRangeWithOnePhase28SemanticTheoremReuseDec29','eb01dcf4734a5d7b4fcc99de18a1d2858c789e03b8d8fef3fecc7b81e8646c28','691ffa5b73585c7decb51754350d286cd6344e0d13451e7e7be4cf141e76cd7c','StockSelectExactOriginalRangeWithOnePhase28SemanticTheoremReuseDec29.R3-spacing-only.strict.log'),('generator','ExactLatestLRSelectedApprovedOriginalDonorWithOnePhase28SemanticReuseDec29','fe5f2f280e8ab5ec64c9f4afe087782c29959b26d5e0d492703d01e7defa576a','d796a046af499afe79f9647737edea93a3a4cc2ec8173453bfcef53c1474bc61','ExactLatestLRSelectedApprovedOriginalDonorWithOnePhase28SemanticReuseDec29.strict.log')]:
 r=q[label];assert r['module']==n and r['source_sha256']==src and r['output_sha256']==o and r['metrics']['exit']==0 and r['metrics']['reason'] is None and not r['metrics']['native_or_old_math_replay']
 assert H(p/(n+'.lean'))==src and H(p/(n+'.olean'))==o and H(p/log)==r['strict_log_sha256']
assert H(p/'ACTUAL-PHASE28-PHASE738-23-OVERLAP-LEAN-METADATA.log')=='17ac114cda56cf00af6ec273ad3c67c5c74a61dacee1b05fed3e74569e883271'
print('ACTUAL_EXACT_ONE_PHASE28_SEMANTIC_SOURCE_CORE_STRICT_RECEIPTS_REUSED_NO_OLD_PROOF')
PYCORE
cp "$S28/StockSelectExactOriginalRangeWithOnePhase28SemanticTheoremReuseDec29.olean" "$core/"
# Both actual bounded core strict receipt files are checked, no standalone strict rerun.
python3 - "$ME" <<'PY'
from pathlib import Path
import hashlib,json,sys
A=Path(sys.argv[1]);H=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
for n,s,o in [
('ExactLatestLRSelectedApprovedOriginalDonorDirectDec29','885c0165e9e660f2c8318fed5a42e3a4f1ca97adb4c1b08fe10a33563de8f4c7','88bc9de5e8858b2c2674731fe2e558eb2db9b3027900c986a1a04000c3af14d7'),
('AuditActualLatestLRSelectedApprovedOriginalDonorDirectDec29','5cc15778f4b35fe17e4bdeff952686916bfaae8d09ba66ce8c6a3a9931f2d0d3','e6c4a72e46ee4b2bfd9d9b387da8c493baa02c8ebc881a46608a5f046669e799')]:
 q=json.load(open(A/'accepted-core-strict'/(n+'.metrics.json')))
 assert q['exit']==0 and q['reason']is None and q['ordinary_core_source_strict_only'] and not q['native_graft_or_old_geometry_replay']
 assert q['source_sha256']==s and q['output_sha256']==o and H(A/(n+'.lean'))==s and H(A/'accepted-core-strict'/(n+'.olean'))==o
PY
export LEAN_PATH="$core" LEAN_KERNEL_PATH="$core" LEAN_NUM_THREADS=1
h(){ sha256sum "$1"|cut -d' ' -f1; }
free_gate
# Exact physical source selection only: no whole donor environments imported and no historical root generation.
python3 "$B/ReceiveExactReachedOriginalRaw.py" "$B/current-donor-catalog.json" "$B/SOURCE-ONLY-ONE-MEASURED-ORIGINAL-UNION.json" "$(h "$B/SOURCE-ONLY-ONE-MEASURED-ORIGINAL-UNION.json")" "$H3_VERIFIED_REAL_PROVIDERS" "$W/by-sha" | tee "$meta/raw438.log"
python3 "$V/ReceiveOnlyExtra28RawFor756OverOriginal438.py" "$B" "$V" "$W/by-sha" | tee "$meta/raw28.log"
python3 "$L/ReceiveOnlyExtra93GenuineOldGeometryFor758.py" "$B" "$V" "$L" "$W/by-sha" | tee "$meta/raw93.log"
P772="$ME/prior-772-physical-provenance-only"
python3 "$P772/ReceiveOnly14Original772Over559VerifiedBySHA.py" "$L" "$P772" "$W/by-sha" | tee "$meta/raw14.log"
cat "$B/future-measured-actual-name-index-with-all-physical-alternatives.tsv" "$V/732-756-added-actual-reached-name-index.tsv" "$L/extra758-name-provider-delta.tsv" "$P772/extra772-only-original-name-index.tsv" > "$W/reached-772.tsv"
python3 "$ME/ReceiveApprovedDonorChainDeltasAndGateFinalRaw.py" "$H3_APPROVED_RAW_CHAIN_SPEC" "$H3_APPROVED_RAW_CHAIN_SPEC_SHA" "$H3_APPROVED_DONOR_SOURCE_DIR" "$P772/direct772-original-573-sparse-physical-locators.json" "$W/reached-772.tsv" "$W/by-sha" "$W/approved-final-donor" "$H3_APPROVED_FINAL_DONOR_SPEC" "$H3_APPROVED_FINAL_DONOR_SPEC_SHA" | tee "$meta/approved-final-source-only-gate.log"
A="$W/approved-final-donor";IFS=$'\t' read -r donorFQN finalFQN st refs < "$A/approved-donor-kernel-vars.tsv"
test -n "$donorFQN" && test -n "$finalFQN" && test -n "$st" && test -n "$refs"
pr="$W/frozen-original-providers"
python3 "$V/FreezeExactFinal756SeparateNativeAndForeignSameNameLineages.py" --catalog "$A/approved-latest-original-provider-catalog.json" --catalog-sha "$(h "$A/approved-latest-original-provider-catalog.json")" --older "$B/no-extra-undeclared-old-providers.json" --older-sha "$(h "$B/no-extra-undeclared-old-providers.json")" --common "$B/common-7716-by-name-original-sha-not-native-attestation.json" --common-sha "$(h "$B/common-7716-by-name-original-sha-not-native-attestation.json")" --name-index "$A/approved-latest-name-index.tsv" --name-index-sha "$(h "$A/approved-latest-name-index.tsv")" --original-raw-by-sha-dir "$W/by-sha" --native-search "$H3_VERIFIED_REAL_PROVIDERS" --latest-parent "$parent" --latest-parent-sha "$priorSha" --standard-json "$B/original-fixed-runtime-and-4873-standard-attested-facets.json.gz" --standard-sha "$(h "$B/original-fixed-runtime-and-4873-standard-attested-facets.json.gz")" --required-native "$V/required124-original-native-owners-and-boundaries.json" --required-native-sha "$(h "$V/required124-original-native-owners-and-boundaries.json")" --out "$pr"
python3 - "$pr/native-union-report.json" <<'PY'
import sys,json
r=json.load(open(sys.argv[1]));assert not r['unresolved'] and not r['unresolved_target_native_roots'] and not r['unconfirmed_actual683_mathlib_eight'],r
PY
# Actual native current first provider Phase28 and original foreign Phase738 SHA, both required.
printf '%s\n' "$H3_VERIFIED_REAL_PROVIDERS" > "$meta/ACTUAL-VERIFIED-NATIVE-SEARCH-PHASE28.txt"
H3_APPROVED_NATIVE_PHASE28_RAW="$(python3 "$S28/PinActualOneNativePhase28SemanticTheoremReuseRaw.py" "$meta/ACTUAL-VERIFIED-NATIVE-SEARCH-PHASE28.txt" "$pr/providers.tsv" "$meta/ACTUAL-ONE-PHASE28-SEMANTIC-RAW-PRECHECK.json")"
export H3_APPROVED_NATIVE_PHASE28_RAW
test -s "$H3_APPROVED_NATIVE_PHASE28_RAW"
export LEAN_PATH="$H3_VERIFIED_REAL_PROVIDERS" LEAN_KERNEL_PATH="$H3_VERIFIED_REAL_PROVIDERS"
free_gate
python3 "$H3_WATCH" 13500000000 1800 "$meta/prior-K.log" "$LEAN_FIXED_BIN/leanchecker" -v "$parent"
grep -Fx "replaying $parent" "$meta/prior-K.log"
export LEAN_PATH="$core" LEAN_KERNEL_PATH="$core"
out="$W/final/$st.olean"
free_gate
python3 "$H3_WATCH" 13500000000 1800 "$meta/stock.log" "$LEAN_FIXED_BIN/lean" -j1 -M12800 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$S28/ExactLatestLRSelectedApprovedOriginalDonorWithOnePhase28SemanticReuseDec29.lean" "$donorFQN" "$finalFQN" "$st" "$refs" "$H3_A9_RAW" "$parent" "$H3_REAL_PRIOR_RAW" "$count" "$pr/providers.tsv" "$pr/full-name-index.tsv" "$pr/closed-native.tsv" "$pr/actual-standard-modules.txt" "$out" 18500 770
grep -F "ACTUAL_LATEST_PRIOR_FULL_CI $parent $count" "$meta/stock.log"
grep -F 'ACTUAL_PHASE28_NATIVE_PROOF_EXACT_PHASE738_PROP_DOCKECK_TRUE RectangularH3.H3Split28.common_phase' "$meta/stock.log"
grep -Fx 'ACTUAL_EXACT_ONE_REVIEWED_PHASE28_THEOREM_SEMANTIC_REUSE_WITH_NEW_ORIGINAL_BODIES_FULL_CI_KERNEL_REPLAY' "$meta/stock.log"
python3 - "$out" <<'PYREUSE'
import sys,pathlib
p=pathlib.Path(sys.argv[1]);a=pathlib.Path(str(p)+'.semantic_reuse.tsv');rows=a.read_text().splitlines()
expected=['APPROVED_THEOREM_SEMANTIC_REUSE_NOT_FULL_CI_EQUAL','RectangularH3.H3Split28.common_phase','Phase28','0b845f525d2eea5b7a3153ea9322e321be9024a8f8046948a0a331b34820f2ba','Phase738','e37eeaccdeda0f4cba3d04f998be42395fbabb7ac0a86e7660034f7b50a6cddf','EXACT_ALPHA_PROP_KERNEL_DOCHECK_TRUE']
assert len(rows)==1 and rows[0].split('\t')==expected
assert not any(q.split('\t')[-1]=='RectangularH3.H3Split28.common_phase' for q in pathlib.Path(str(p)+'.selected.tsv').read_text().splitlines())
print('ACTUAL_SEMANTIC_REUSE_ONE_ONLY_NOT_CLAIMING_FOREIGN_PROOF_BODY_FULL_CI_EQUAL')
PYREUSE
grep -F 'ACTUAL_NATIVE_FOURTH_ONLY_LR_OTHER_FIVE_LITERAL_IDENTICAL' "$meta/stock.log"
grep -F 'ACTUAL_FOURTH_ROOT_TRANSITIVE_STD3_ONLY' "$meta/stock.log"
grep -F 'ACTUAL_APPROVED_ORIGINAL_DONOR_NATIVE_LR_SAVED_AWAITS_EXACT_AUDIT_AND_INDEPENDENT_K' "$meta/stock.log"
test -s "$out"
export LEAN_PATH='' LEAN_KERNEL_PATH=''
python3 "$H3_WATCH" 4000000000 360 "$meta/raw-audit.log" "$LEAN_FIXED_BIN/lean" -j1 -M3700 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$ME/AuditActualLatestLRSelectedApprovedOriginalDonorDirectDec29.lean" "$donorFQN" "$finalFQN" "$st" "$H3_REAL_PRIOR_RAW" "$out" "$out.selected.tsv" "$pr/providers.tsv" "$parent" "$H3_A9_RAW" "$count"
grep -F 'INDEPENDENT_ACTUAL_FOURTH_LR_APPROVED_DONOR_OTHER_FIVE_LITERAL_IDENTICAL' "$meta/raw-audit.log"
export LEAN_PATH="$W/final:$H3_VERIFIED_REAL_PROVIDERS" LEAN_KERNEL_PATH="$W/final:$H3_VERIFIED_REAL_PROVIDERS"
free_gate
python3 "$H3_WATCH" 13500000000 1800 "$meta/final-K.log" "$LEAN_FIXED_BIN/leanchecker" -v "$st"
grep -Fx "replaying $st" "$meta/final-K.log"
cp "$H3_REAL_PRIOR_SPEC" "$meta/APPROVED-LATEST-PRIOR-SPEC.json";cp "$H3_REAL_PRIOR_RECEIPT" "$meta/APPROVED-LATEST-PRIOR-RECEIPT.json"
cp "$H3_ACTUAL_SEPARATE_R4T_PARENT_RECEIPT" "$meta/ACTUAL-SEPARATE-OLD-R4T-PARENT-K-RECEIPT.json"
cp "$H3_ONE_PHASE28_SEMANTIC_CORE_PACK" "$meta/actual-one-phase28-semantic-core-source-and-receipts.tar.xz"
cp "$W/provenance/previous-source-pinned-Git-readback.json" "$pr/native-union-report.json" "$meta/"
sha256sum "$out" > "$meta/verified-exact-output.sha256"
cp "$H3_APPROVED_FINAL_DONOR_SPEC" "$meta/EXACT-APPROVED-FINAL-DONOR-REVIEW.json";cp "$H3_APPROVED_RAW_CHAIN_SPEC" "$meta/EXACT-APPROVED-CHAIN-REVIEW.json"
cp "$A/review-support.json" "$meta/EXACT-ORIGINAL-DONOR-REVIEW-SUPPORT.json"
python3 - "$W" "$st" "$parent" "$priorSha" <<'PY'
from pathlib import Path
import sys,json,hashlib
w=Path(sys.argv[1]);s=sys.argv[2];p=sys.argv[3];h=sys.argv[4];v=w/'final'/(s+'.olean')
receipt={'actual_accepted':True,'actual_module':s,'actual_raw_sha256':hashlib.sha256(v.read_bytes()).hexdigest(),'actual_raw_bytes':v.stat().st_size,'actual_parent_module':p,'actual_parent_sha256':h,'exact_type':f'RectangularH3.H3Exact ↔ RectangularH3.Backwards107.YearEnd.{s}.after','stock_doCheck_true':True,'std3_only':True,'fresh_prior_and_final_independent_K_exit0':True,'original_approved_selected_type_and_body_and_other_five_verified':True,'actual_changed_only_literal_path':'LR','whole_U4_closed':False,'official_remote_readback_and_independent_cold_restore_still_required':True,'source_core_separate_accepted_no_previous_math_replay':True,'reviewed_existing_native_theorem_semantic_reuse_count':1,'reviewed_existing_native_theorem_name':'RectangularH3.H3Split28.common_phase','foreign_proof_full_ci_body_differs':True,'native_exact_original_proposition_temporary_kernel_witness_checked':True}
(w/'logs'/'ACTUAL-READY-FOR-ROOT-REVIEW-NOT-YET-REMOTE.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
PY
printf '%s\n' "Actual LR verification candidate ready for publisher's independent readback/fresh restore. U4 whole open. No Git mutation." > "$meta/RETURN-FOR-INDEPENDENT-REVIEW.txt"
