#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}; S=${2:?D9 active stage}; P=${3:?D9 accepted chart stage}
V4=/tmp/h3-third-wing-a17-fourth-1015-nvXno2
V3=/tmp/h3-third-wing-a17-third-0959-loMS3H
V2=/tmp/h3-third-wing-a17-second-B7e9oL
V1=/tmp/h3-third-wing-a17-first-9Ijcm2
ODD=/tmp/h3-case3a-odd-0959
COMB=/tmp/h3-case3a-two-high-integer-0941-Fm55bL
TWO=/tmp/h3-case3a-two-0941
H=/tmp/h3-case3a-high-integer-0941-AleKb8
LOW=/tmp/h3-case3a-divisible-0925
W=$B/h3-g9-third-exact; T=$B/h3-third-legacy-exact; R=$B/h3-durable-restart
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
# Byte-for-byte accepted Fourth regenerate.sh order before the final two unique D9 dirs.
export LEAN_PATH="$V4:$ODD/obj:$V3:$COMB:$TWO/obj:$H:$LOW/obj:$V2:$V1:/tmp/centered-width-recovery/obj:$B/h3-centered-next25/obj:$B/h3-centered-next42/obj:$B/h3-centered-next74/obj:$W/obj:$B/h3-sixone-eta-overlay/obj:$T/wide-analytic-obj:$T/archive-binary-obj:$T/obj:$B/h3-third-geometry-rehydrate/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$S/obj:$P/obj"
export B S
(cd "$V4"; sha256sum -c --quiet SHA256SUMS)
sha256sum -c --quiet "$V4/COMPATIBLE_INPUTS_SHA256SUMS"
(cd "$S/src"; sha256sum -c --quiet "$S/log/Case3aD9Plateau1031.accepted")
for n in Case3aD9Chart1015 Case3aD9Actual1015 Case3aD9Color0Cert1015; do
  (cd "$P/src"; sha256sum -c --quiet "$P/log/$n.accepted")
done
printf '%s\n' "$LEAN_PATH" > "$S/log/EXACT-A17-FOURTH-LEAN-PATH"
cd "$B/h3-restored-v4"
lake env flock -w 100 "$B/h3-recovery-tools/lean.lock" timeout 29 bash -c '
  set -euo pipefail
  n=OfficialAfterA17FourthAndCase3aD91031
  cd "$S/src"
  awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.strict.mem"
  test "$(cat "$S/log/$n.strict.mem")" -ge 4450000
  timeout 14 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict"; then exit 1; fi
  sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" > "$S/log/$n.strict-ok"
  awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.kernel.mem"
  test "$(cat "$S/log/$n.kernel.mem")" -ge 4450000
  timeout 13 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
  if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.kernel"; then exit 1; fi
  sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" "$S/log/$n.kernel" > "$S/log/$n.accepted"
'
