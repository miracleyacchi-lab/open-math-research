#!/bin/bash
# Exactly authorized compatible R93/96 three stage group; no old JDirect import.
set -euo pipefail
R=$PWD;G=$R/h3-dot-fa-graft2039
N=$G/jdirect-compatible-light-owner-stages-source2039-v1
S=$G/jdirect-compatible-current-F36-restricted-stages2039-v1
P=$R/h3-dot-integration-verified/jdirect-compatible-F36-two-owner-literal2039-v2
D=$G/jdirect-compatible-r9396-three-stage-execution-source2039-v1
test "$#" -eq 2 && test "$2" = parent-approved-actual-JDirectCompat-R9396-stage-range
case "$1" in 1|2|3|1-3|2-3) ;; *) exit 5;; esac
case "$1" in 1) stages=(1);;2) stages=(2);;3) stages=(3);;1-3) stages=(1 2 3);;2-3) stages=(2 3);;esac
H(){ sha256sum "$1"|cut -d' ' -f1; }
test "$(H "$N/SOURCE.sha256")" = 782c5162cf9cd1ece9b44381594a68665d1658e56cf09324e05f10712d3688f2
(cd "$N";sha256sum -c SOURCE.sha256 >/dev/null)
test "$(H "$S/SOURCE.sha256")" = c4191c244bc10582cb9962feb4468405fc6761b24e0c679e63603e4f98718b0a
(cd "$S";sha256sum -c SOURCE.sha256 >/dev/null)
HOWNER=474e419450a13786afa5d97c041ed177fd8238833db997da8f839bc25da5d557
test "$(H "$P/F36-TWO-OWNER-COMPATIBILITY-READONLY-ACCEPTED.sha256")" = "$HOWNER"
(cd "$P";sha256sum -c F36-TWO-OWNER-COMPATIBILITY-READONLY-ACCEPTED.sha256 >/dev/null)
for ST in "${stages[@]}";do
 S3=$(printf '%03d' "$ST")
 case "$ST" in
  1) HST=e6469a8773db976f4d7427b3d0ddd5495763acbdba12c64e2b1cf466bc17f090;NAMES=169;;
  2) HST=c542f8b4a29e9ac7bba195a8c205b1570aaac91d0d264bb52fe2b268dec42bf0;NAMES=137;;
  3) HST=9c51d27031334e04d51d68c7581db2f8ab0e87d72fe4558046679f9ea2efa4bc;NAMES=99;;
 esac
 W=$R/h3-dot-integration-verified/fa-jdirect-compatible-r9396-stage${S3}-2039-v1
 test ! -e "$W"
 test "$(H "$S/stage-$S3/STAGE-SOURCE.sha256")" = "$HST"
 test "$(df -B1 --output=avail "$R"|tail -1)" -ge $((1717986918+10*1024*1024))
 test "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge 7864320
 PRIOR=$G/JDirectCompatibleR9396Stage${S3}PriorActual2039.json
 python "$D/prepare_prior_and_archive_compatible2039.py" --workspace "$R" --mode prior --stage "$ST" --prior "$PRIOR"
 PR=$(H "$PRIOR")
 echo "ACTUAL JDirectCompatible stage $S3 start $(date -u +%FT%TZ)"
 python "$N/replay_jdirect_compatible_light_owner_stage2039.py" --workspace "$R" --phase preflight --work "$W" --stage "$ST" --series JDirectCompat --cap-mib 6000 --inventory "$G/jdirect-low-three-source-plan2039-v5/metadata/provider-census.json" --inventory-sha256 0d47db52e48b3903b922d86ab1334cc8e637c39b5b019087308a0c80b72ff496 --prep "$G/jdirect-low-three-raw-prep2039-v5/RAW-PREP.json" --prep-sha256 62e07273e66130c788bb85b6de1038d12b13fffa17c3134f6c6c260fbbfe7ad7 --prep-manifest-sha256 073e543c9de6498cd2f215fc900936c45eb607c9d2e7600df0b1d5828949baf3 --identity "$G/jdirect-low-three-terminal-identity2039-v1/TERMINAL-IDENTITY-REPORT.json" --identity-sha256 494cce62fde123f399a6dabead1de0387e4e203afff8f6308a62e0428a22cbdc --graph "$G/jdirect-low-three-compare2039-v1/generated-family-graph.log" --graph-sha256 9ba0af125106c0ebb14884b582c33e165ab97cc80d2daef373d1a088901a7752 --stage-source "$S/stage-$S3" --stage-source-manifest-sha256 "$HST" --prior-stages "$PRIOR" --prior-stages-sha256 "$PR" --owner-receipt "$P" --owner-receipt-sha256 "$HOWNER" --authorization parent-approved-this-actual-phase
 grep -q "ACTUAL_IMPORTED_PREFLIGHT_PASS normalized_unique=$NAMES" "$W/actual-import-preflight.log"
 PRE=$(H "$W/PREFLIGHT-ACCEPTED.sha256")
 python "$N/replay_jdirect_compatible_light_owner_stage2039.py" --workspace "$R" --phase graft --work "$W" --stage "$ST" --series JDirectCompat --cap-mib 6000 --prior-phase-manifest-sha256 "$PRE" --authorization parent-approved-this-actual-phase
 GRAFT=$(H "$W/GRAFT-STRICT-K-ACCEPTED.sha256")
 python "$N/replay_jdirect_compatible_light_owner_stage2039.py" --workspace "$R" --phase audit --work "$W" --stage "$ST" --series JDirectCompat --cap-mib 6000 --prior-phase-manifest-sha256 "$GRAFT" --authorization parent-approved-this-actual-phase
 grep -q "^COMPARE_TOTAL"$'\t'"$NAMES"$'\tmismatches=0$' "$W/selected.raw-identity.log"
 (cd "$W";sha256sum -c UNIFORM-STAGE-ACCEPTED.sha256 >/dev/null)
 python "$D/prepare_prior_and_archive_compatible2039.py" --workspace "$R" --mode archive --stage "$ST" --prior "$PRIOR"
 echo "ACTUAL JDirectCompatible stage $S3 ALL5 PASS $(date -u +%FT%TZ)"
 df -B1 "$R"|tail -1
done
