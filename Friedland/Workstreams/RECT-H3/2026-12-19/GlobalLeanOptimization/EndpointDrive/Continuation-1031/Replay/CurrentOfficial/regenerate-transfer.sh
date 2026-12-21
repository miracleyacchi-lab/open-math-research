#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
D=$(cd "$(dirname "$0")" && pwd)
m=OfficialAfterThirdWingA17FifthD9Transferred1031
mode=${2:-both}
A17PRE=/tmp/h3-third-wing-a17-fifth-1031-yOrFra
[[ "$mode" = strict || "$mode" = kernel || "$mode" = both ]]
S=$(realpath "${D9_FINAL_STAGE:-/tmp/h3-case3a-d9-colour-1031}")
P=$(realpath "${D9_BASE_STAGE:-/tmp/h3-case3a-d9-1015}")
R=$B/h3-durable-restart
W=$B/h3-g9-third-exact
T=$B/h3-third-legacy-exact
A4=/tmp/h3-third-wing-a17-fourth-1015-nvXno2
A3=/tmp/h3-third-wing-a17-third-0959-loMS3H
A2=/tmp/h3-third-wing-a17-second-B7e9oL
A1=/tmp/h3-third-wing-a17-first-9Ijcm2
ODD=/tmp/h3-case3a-odd-0959
TWO=/tmp/h3-case3a-two-0941
LOW=/tmp/h3-case3a-divisible-0925
HI=/tmp/h3-case3a-high-integer-0941-AleKb8
COMB=/tmp/h3-case3a-two-high-integer-0941-Fm55bL
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
IFS= read -r exact_order <"$S/log/EXACT-A17-FOURTH-LEAN-PATH"
export LEAN_PATH="$D:$A17PRE:$exact_order"
printf '%s\n' "$LEAN_PATH" >"$D/ACTIVE-LEAN-PATH"
IFS=':' read -ra roots <<< "$LEAN_PATH"
active_object() {
 local n=$1 r
 for r in "${roots[@]}"; do
   if [[ -s "$r/$n.olean" ]]; then printf '%s\n' "$r/$n.olean"; return; fi
 done
 return 1
}
printf '%s  %s\n' 4b928ca36926418077ffec038844b2e31fa5d738f1e7736e24b71c7f806aa2c7 "$(active_object SixOneD1Balanced)" \
 09a7712efbf7c1cc7a49d35bfd492cfa7d36a7f146c0007aa1d76208bb3d886c "$(active_object SixOneOddBudgetD1)" \
 a948c3879a64cd817240735d874360582e3dc8811517289276a35407417812e3 "$(active_object OfficialAfterA17FourthAndCase3aD91031)" >"$D/EXACT-SHADOW-PINS"
sha256sum -c "$D/EXACT-SHADOW-PINS"
d9root=OfficialAfterA17FourthAndCase3aD91031
check_d9() {
 local stage=$1 n=$2
 [[ -s "$stage/log/$n.accepted" ]] || { printf 'Pending D9 K: %s\n' "$n" >&2; exit 76; }
 (cd "$stage/src"; sha256sum -c --quiet "$stage/log/$n.accepted")
 grep -Fq '"exit": 0' "$stage/log/$n.strict"
 grep -Fq '"exit": 0' "$stage/log/$n.kernel"
}
# Acceptance, not file existence alone. No A17 Lean until actual and exact latest D9 K.
check_d9 "$S" "$d9root"
check_d9 "$S" Case3aD9Joined1031
check_d9 "$S" Case3aD9Plateau1031
check_d9 "$P" Case3aD9Actual1015
check_d9 "$P" Case3aD9Chart1015
check_d9 "$P" Case3aD9Color0Cert1015
for i in {1..9}; do check_d9 "$S" "Case3aD9Color${i}Cert1015"; done
(cd "$B"; sha256sum -c --quiet "$A4/COMPATIBLE_INPUTS_SHA256SUMS")
if [[ ! -f "$D/D9-COMPATIBLE-INPUT-PINS" ]]; then
 sha256sum -- "$S"/obj/*.olean "$P"/obj/{Case3aD9Actual1015,Case3aD9Chart1015,Case3aD9Color0Cert1015}.olean "$A4"/{OfficialAfterThirdWingA17Fourth1015,ThirdWingThinA17Part03}.olean "$B/h3-residual-1015/obj/Case3aRemainingAfterD21015.olean" "$B/h3-g9-third-exact/obj/Case3aLowRoute.olean" "$B/h3-third-geometry-rehydrate/obj/ThirdGridReceiptBridgeNext.olean" > "$D/D9-COMPATIBLE-INPUT-PINS"
fi
(cd "$B"; sha256sum -c --quiet "$D/D9-COMPATIBLE-INPUT-PINS")
(cd "$A17PRE"; sha256sum -c --quiet A17FifthLive1031.accepted ThirdWingThinA17Part04.accepted)
sha256sum -- "$A17PRE"/{A17FifthLive1031,ThirdWingThinA17Part04}.olean > "$D/A17-INPUT-PINS"
if [[ -s "$D/$m.accepted" ]]; then
  (cd "$D"; sha256sum -c --quiet "$m.accepted")
  printf 'Verified saved receipt for %s; no replay\n' "$m"
  exit 0
fi
lease() (
 local kind=$1
 exec 9<"$B/h3-recovery-tools/lean.lock"
 local start=$(date +%s)
 flock -w "${PART04_WAIT_SECONDS:-30}" -x 9 || exit 75
 local mem=$(awk '/^MemAvailable:/ {print $2;exit}' /proc/meminfo)
 [[ "$mem" -ge 4450000 ]] || exit 75
 printf '%s %s guardWaitSeconds=%s MemAvailableKiB=%s\n' "$m" "$kind" "$(( $(date +%s) - start ))" "$mem" > "$D/$m.$kind.guard"
 cd "$B/h3-restored-v4"
 if [[ "$kind" = strict ]]; then
  python3 "$W/run-process-metrics.py" timeout 75 lake env bash -c 'cd "$1"; exec lean -j1 -M3350 -DwarningAsError=true -o "$2.olean" "$2.lean"' invoke "$D" "$m" >"$D/$m.strict.log" 2>&1
 else
  python3 "$W/run-process-metrics.py" timeout 75 lake env bash -c 'cd "$1"; exec leanchecker -v "$2"' invoke "$D" "$m" >"$D/$m.kernel.log" 2>&1
 fi
)
if [[ "$mode" != kernel && ! -s "$D/$m.strict-ok" ]]; then
 lease strict || { rc=$?; test ! -s "$D/$m.strict.log" || cat "$D/$m.strict.log"; exit "$rc"; }
 grep -Fq '"exit": 0' "$D/$m.strict.log"
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.strict.log"; then exit 1; fi
 (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" >"$m.strict-ok")
 cat "$D/$m.strict.guard" "$D/$m.strict.log"
fi
if [[ "$mode" != strict ]]; then
 (cd "$D"; sha256sum -c --quiet "$m.strict-ok")
 lease kernel || { rc=$?; test ! -s "$D/$m.kernel.log" || cat "$D/$m.kernel.log"; exit "$rc"; }
 grep -Fq '"exit": 0' "$D/$m.kernel.log"
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.kernel.log"; then exit 1; fi
 (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" "$m.strict.guard" "$m.kernel.guard" >"$m.accepted")
 cat "$D/$m.kernel.guard" "$D/$m.kernel.log" "$D/$m.accepted"
fi
