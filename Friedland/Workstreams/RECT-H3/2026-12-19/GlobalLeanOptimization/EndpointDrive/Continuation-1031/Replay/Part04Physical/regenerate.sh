#!/usr/bin/env bash
set -euo pipefail
: "${1:?restored workspace root}" "${2:?integer-low staging directory}" "${3:?first A17 staging directory}" "${4:?second A17 staging directory}" "${5:?accepted high integer staging directory}" "${6:?accepted D2 staging directory}" "${7:?accepted combined integer staging directory}" "${8:?accepted third A17 staging directory}" "${9:?accepted odd D2 staging directory}" "${10:?accepted fourth A17 staging directory}" "${11:?new staging directory}" "${12:?one module name (proof phases stay split)}"
cd -- "$1"
LOW=$(realpath "$2"); A1=$(realpath "$3"); A2=$(realpath "$4"); H=$(realpath "$5"); TWO=$(realpath "$6"); COMB=$(realpath "$7"); A3=$(realpath "$8"); ODD=$(realpath "$9"); A4=$(realpath "${10}"); D=$(realpath "${11}"); m=${12}; D9=${D9_STAGE:-/tmp/h3-case3a-d9-1015}
B=$PWD
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"

export LEAN_PATH="$D:$D9/obj:$A4:$ODD/obj:$A3:$COMB:$TWO/obj:$H:$LOW/obj:$A2:$A1:$LEAN_PATH"
cat <<INPUTS | sha256sum -c --strict
350e8241cf47c1bc4ba25c55976aae80418e10c30f1b80cb05dac0fa87625e24  $A4/OfficialAfterThirdWingA17Fourth1015.olean
3a7e76baf01f77c72758582314701559b8b3b4233954951bc84757dfd6c67b2e  $ODD/obj/OfficialAfterA17ThirdAndCase3aTwoOdd1000.olean
63828038bbf4cd774887682c44db12e5e2888bfbc42b725d5c9da0d7592d3aff  $A3/OfficialAfterThirdWingA17Third0959.olean
015575f42b1a725ec7f4b2fdc5cd7e458ddadc211b9af3fffea66b4ca19c7bbb  $COMB/OfficialAfterCase3aTwoAndHighInteger0941.olean
1cdd4fb8b07f73aec0cbef2f1fae82df82845be51c739db9e1d3df60aa4e098f  $B/h3-third-geometry-rehydrate/obj/ThirdGridReceiptBridgeNext.olean
052724c86c9f6a24884d9e51c9cd4bf5753d22a6579d98299486c66962cef73c  $H/OfficialAfterA17SecondLowAndHighInteger0941.olean
73f5a54ed3c217cf9bdbb303b8584a42636b4d41f2b3e70ccde06f388e38444d  $TWO/obj/OfficialAfterCase3aTwoInteger0941.olean
9461cf54b3fa21b9d85654cffefa16ccd0eee1470aab7131cbdc66bd0728d3ef  $LOW/obj/AxisGraphRemainder.olean
b284ae840e9bc26927b35699193a065589837343b2e195b226db51a0a94affd7  $LOW/obj/Case3aLowInteger0925.olean
c6107b79563cf295e86a8f5eeed8f2cc9328d322052b5c1ed470e9f72ffd29eb  $LOW/obj/OfficialAfterA17SecondAndCase3aLowInteger0925.olean
56d9fd3670283fc3854233cc061aa9694470708770d8ee3480408a8514a84def  $A2/OfficialAfterThirdWingA17Second0925.olean
74fae6c06b520681140ea13883ce958d657db5aa03e437b0c4d49a0fe1c21cf9  $A1/OfficialAfterThirdWingA17First0910.olean
INPUTS

case "$m" in
  A17FifthLive1031) ;;
  A17FifthLiveAfterD91031)
     test -s "$D9/log/OfficialAfterA17FourthAndCase3aD91015.accepted"
     test -s "$D/A17FifthLive1031.accepted"
     ;;
  ThirdWingThinA17Part04)
     test -s "$D/A17FifthLive1031.accepted"
     if [[ -s "$D9/log/OfficialAfterA17FourthAndCase3aD91015.accepted" ]]; then
       test -s "$D/A17FifthLiveAfterD91031.accepted"
     fi ;;
  OfficialAfterThirdWingA17FifthD91031)
     test -s "$D/A17FifthLiveAfterD91031.accepted"
     test -s "$D/ThirdWingThinA17Part04.accepted" ;;
  OfficialAfterThirdWingA17Fifth1031)
     test ! -s "$D9/log/OfficialAfterA17FourthAndCase3aD91015.accepted"
     test -s "$D/A17FifthLive1031.accepted"
     test -s "$D/ThirdWingThinA17Part04.accepted" ;;
  *) exit 2 ;;
esac
# Resources: non-blocking lock by default. Never replay a passed module.
if [[ -f "$D/$m.accepted" ]]; then
  echo 'Already accepted; no replay' >&2
  exit 2
fi
(
 exec 9<"$B/h3-recovery-tools/lean.lock"
 start=$(date +%s)
 if [[ -n ${PART04_GUARD_WAIT_SECONDS:-} ]]; then
   flock -w "$PART04_GUARD_WAIT_SECONDS" -x 9 || exit 75
 else
   flock -n -x 9 || exit 75
 fi
 awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo || exit 75
 printf '%s guardWaitSeconds=%s\n' "$m" "$(( $(date +%s) - start ))"
 cd "$B/h3-restored-v4"
 python3 "$W/run-process-metrics.py" timeout 150 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m" >"$D/$m.strict.log" 2>&1 || { cat "$D/$m.strict.log"; exit 1; }
 cat "$D/$m.strict.log"
 python3 "$W/run-process-metrics.py" timeout 150 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m" >"$D/$m.kernel.log" 2>&1 || { cat "$D/$m.kernel.log"; exit 1; }
 cat "$D/$m.kernel.log"
 if grep -E 'sorryAx|Lean.ofReduceBool|native_decide' "$D/$m.strict.log" "$D/$m.kernel.log"; then exit 1; fi
 cd "$D"
 sha256sum -- "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" >"$m.accepted"
 cat "$m.accepted"
)
