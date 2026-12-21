#!/bin/bash
# Rebuild only the changed reverse slice in a new directory. Never replace
# an original .olean, and never reuse a candidate lacking a hash receipt.
set -euo pipefail
B="$(realpath "${1:?workspace}")"
src="$(realpath "${2:?isolated candidate sources}")"
D="$(realpath "${3:?new relink working directory}")"
test "$(basename "$D")" != obj
mkdir -p "$D/obj" "$D/log"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
P="$B/h3-restored-v4"
latest=$(cat "$B/h3-high-d7-frontier-1139.XjnO7N/inputs/ACTIVE-LEAN-PATH")
old=$(cat "$B/h3-high-latest-1104.iGrh7B/ACTIVE-LEAN-PATH")
cd "$P"
export LEAN_PATH="$D/obj:$D/pins:$latest:$old:$(lake env printenv LEAN_PATH)"
lean --version | grep -F '4.33.1'
timed="$B/h3-g29-rehydrate/run_timed.py"
test -f "$timed"
(cd "$D/pins"; sha256sum -c --quiet "$D/PIN-SHA256")
(cd /tmp/h3-case3a-d7-official-1104-MiZuhZ; sha256sum -c --quiet OfficialAfterA17FifthD9AndD71104.accepted EXACT-ROOT-INPUT-PINS)
run() (
 local m="$1"
 local log="$D/log/$m"
 local start="$(date +%s%N)"
 awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
 python "$timed" "$log.strict" timeout 50 lean -j1 -M3350 -DwarningAsError=true \
   -R "$src" -o "$D/obj/$m.olean" "$src/$m.lean" >"$log.strict.log" 2>&1 || { cat "$log.strict.log"; exit 1; }
 if grep -Eq 'sorryAx|Lean.ofReduceBool' "$log.strict.log"; then cat "$log.strict.log"; exit 1; fi
 awk '/^MemAvailable:/ {exit $2<4450000?1:0}' /proc/meminfo
 python "$timed" "$log.kernel" timeout 50 leanchecker -v "$m" >"$log.kernel.log" 2>&1 || { cat "$log.kernel.log"; exit 1; }
 sha256sum "$src/$m.lean" "$D/obj/$m.olean" "$log.strict.log" "$log.kernel.log" >"$log.passed-sha256"
 local end="$(date +%s%N)"
 echo "module=$m held_ms=$(( (end-start)/1000000 ))"
)

mapfile -t units < <(tail -n +2 "$src/RELINK-INPUTS.tsv" | cut -f2)
units+=(OfficialHighAfterD7Relink1159)
i=0
while ((i<${#units[@]})); do
  m="${units[i]}"
  if [[ -f "$D/pins/$m.olean" || -f "$D/log/$m.skip-verified-alias" ]]; then ((i+=1)); continue; fi
  if [[ -f "$D/log/$m.passed-sha256" ]]; then sha256sum -c --quiet "$D/log/$m.passed-sha256"; ((i+=1)); continue; fi
  exec 9<"$B/h3-recovery-tools/lean.lock"
  wait="$(date +%s%N)"
  flock -w 360 9
  start="$(date +%s%N)"
  echo "group_start=$m wait_ms=$(( (start-wait)/1000000 ))"
  n=0
  while ((i<${#units[@]} && n<3 && $(date +%s%N)-start<22000000000)); do
    m="${units[i]}"
    if [[ ! -f "$D/pins/$m.olean" && ! -f "$D/log/$m.skip-verified-alias" ]]; then
      if [[ -f "$D/log/$m.passed-sha256" ]]; then sha256sum -c --quiet "$D/log/$m.passed-sha256"; else run "$m"; ((n+=1)); fi
    fi
    ((i+=1))
  done
  echo "group_end=$m hold_ms=$(( ($(date +%s%N)-start)/1000000 ))"
  exec 9<&-
done
