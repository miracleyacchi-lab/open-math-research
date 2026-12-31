#!/bin/bash
# Exactly authorized compatible R94 six stage group; no old JDirect import.
set -euo pipefail
R=$PWD;G=$R/h3-dot-fa-graft2039
N=$G/jdirect-compatible-light-owner-stages-source2039-v1
S=$G/jdirect-compatible-current-F36-restricted-stages2039-v1
P=$R/h3-dot-integration-verified/jdirect-compatible-F36-two-owner-literal2039-v2
D=$G/jdirect-compatible-r94-six-stage-execution-source2039-v1
test "$#" -eq 2 && test "$2" = parent-approved-actual-JDirectCompat-R94-stage-range
case "$1" in
  4) stages=(4);;5) stages=(5);;6) stages=(6);;7) stages=(7);;8) stages=(8);;9) stages=(9);;
  4-5) stages=(4 5);;6-7) stages=(6 7);;8-9) stages=(8 9);;
  *) exit 5;;
esac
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
  4) HST=a50893f0ae38e9f151a5f376f020f1c8afb9dd28051a4fa7f7524e3011da1a02;NAMES=199;;
  5) HST=5ac9f71d8ad178128810eadd4dbe61dfcac6e9122356ceff64257831cf2891be;NAMES=200;;
  6) HST=84e19b947af78347cc78ef28a3d0469c63f050ddb0b1ea9369ff4b787261f7e6;NAMES=200;;
  7) HST=cab98c0f6872050c4084ee28e553d2a2c961a417d40f55b80e4e3182208a208e;NAMES=200;;
  8) HST=2a86d47ff328dd8abb5b2ec7cbb46fb7f1d308e274a9bc1e65dda5fac3092045;NAMES=200;;
  9) HST=fc996558d2267c393be54e58bd8acab4be0f36af706942a88f5e5ac7131b74a6;NAMES=167;;
 esac
 W=$R/h3-dot-integration-verified/fa-jdirect-compatible-r94-stage${S3}-2039-v1
 test ! -e "$W"
 test "$(H "$S/stage-$S3/STAGE-SOURCE.sha256")" = "$HST"
 test "$(df -B1 --output=avail "$R"|tail -1)" -ge $((1717986918+10*1024*1024))
 test "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge 7864320
 PRIOR=$G/JDirectCompatibleR94Stage${S3}PriorActual2039.json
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
