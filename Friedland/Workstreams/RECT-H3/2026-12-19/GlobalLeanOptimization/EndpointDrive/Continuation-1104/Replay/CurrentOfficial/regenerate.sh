#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}")
m=${2:-OfficialAfterA17FifthD9AndD71104}
D=$(cd "$(dirname "$0")" && pwd)
S=$(realpath "${D7_STAGE:-$B/h3-case3a-d7-1031}")
A=/tmp/h3-third-wing-a17-fifth-post-d9-1031-8aq3w1
N=/tmp/h3-case3a-d9-colour-1031
W=$B/h3-g9-third-exact
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
IFS= read -r accepted_path <"$A/ACTIVE-LEAN-PATH"
export LEAN_PATH="$D:$S/obj:$accepted_path:$B/h3-residual-1015/obj:$B/h3-residual-0959/obj"
(cd "$A"; sha256sum -c --quiet OfficialAfterThirdWingA17FifthD9Transferred1031.accepted)
(cd "$N/src"; sha256sum -c --quiet "$N/log/Case3aD9LatestLive1031.accepted")
python3 "$D/check-d7-k.py" "$S" "$B/h3-durable-restart/sealed" > "$D/D7-INPUT-PINS"
printf '%s\n' "$LEAN_PATH" > "$D/ACTIVE-LEAN-PATH"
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
 cd9ac3204c55ae2c6b2e11f17757cc56547fb45d53237b70bfea7828c10a8da7 "$(active_object OfficialAfterThirdWingA17FifthD9Transferred1031)" \
 666ae5f48768d50ee5f5665c3e8ea64fd6b0a8ef589786c7299f6fbb5bd0a808 "$(active_object Case3aD9LatestLive1031)" >"$D/EXACT-ROOT-INPUT-PINS"
sha256sum -c "$D/EXACT-ROOT-INPUT-PINS"
case "$m" in
 OfficialAfterA17FifthD9AndD71104) ;;
 Case3aD7LatestLive1104) (cd "$D"; sha256sum -c --quiet OfficialAfterA17FifthD9AndD71104.accepted) ;;
 *) exit 2 ;;
esac
if test -s "$D/$m.accepted"; then (cd "$D"; sha256sum -c --quiet "$m.accepted"); exit 0; fi
lease() (
 local kind=$1
 exec 9<"$B/h3-recovery-tools/lean.lock"
 local start=$(date +%s)
 flock -w "${D7_WAIT_SECONDS:-25}" -x 9 || exit 75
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
if [[ ! -s "$D/$m.strict-ok" ]]; then
 lease strict || { rc=$?; test ! -s "$D/$m.strict.log" || cat "$D/$m.strict.log"; exit "$rc"; }
 grep -Fq '"exit": 0' "$D/$m.strict.log"
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.strict.log"; then exit 1; fi
 (cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" >"$m.strict-ok")
 cat "$D/$m.strict.guard" "$D/$m.strict.log"
fi
(cd "$D"; sha256sum -c --quiet "$m.strict-ok")
lease kernel || { rc=$?; test ! -s "$D/$m.kernel.log" || cat "$D/$m.kernel.log"; exit "$rc"; }
grep -Fq '"exit": 0' "$D/$m.kernel.log"
if grep -E "sorryAx|Lean.ofReduceBool|native_decide" "$D/$m.kernel.log"; then exit 1; fi
(cd "$D"; sha256sum "$m.lean" "$m.olean" "$m.strict.log" "$m.kernel.log" "$m.strict.guard" "$m.kernel.guard" >"$m.accepted")
cat "$D/$m.kernel.guard" "$D/$m.kernel.log" "$D/$m.accepted"
