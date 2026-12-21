#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace root}
S=${2:?staging dir}
L="$B/h3-recovery-tools/lean.lock"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$B/h3-band-rehydrate/obj:$B/h3-third-legacy-exact/obj:${LEAN_PATH:-}"
export S B
cd "$B/h3-restored-v4"
lake env bash -s -- "$L" <<'INNER'
set -euo pipefail
L=$1
cd "$S/src"
 
export B S
compile_one() {
  local n=$1
  if [[ -s "$S/obj/$n.olean" && -s "$S/log/$n.accepted" ]]; then
    sha256sum -c --quiet "$S/log/$n.accepted"
    return
  fi
  flock -w 180 "$L" bash -c '
   set -euo pipefail
   n=$1
   awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "$S/log/$n.mem"
   test "$(cat "$S/log/$n.mem")" -ge 4450000
   timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j2 -M3350 -DwarningAsError=true -o "$S/obj/$n.olean" "$n.lean" > "$S/log/$n.strict" 2>&1
   timeout 130 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "$S/log/$n.kernel" 2>&1
   grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "$S/log/$n.strict" "$S/log/$n.kernel" && exit 1 || true
   sha256sum "$n.lean" "$S/obj/$n.olean" "$S/log/$n.strict" "$S/log/$n.kernel" > "$S/log/$n.accepted"
  ' _ "$n"
  printf 'PASS %s\n' "$n"
}
while read -r n; do
  case "$n" in
   ContactOpen)
      cmp "$n.lean" "$B/h3-third-legacy-exact/src/$n.lean"
      sha256sum "$B/h3-third-legacy-exact/obj/$n.olean" > "$S/log/$n.reuse" ;;
   Coverage|GridBase|Target|ProjectedLift|ModularLift|ProjectedTangent)
      cmp "$n.lean" "$B/h3-band-rehydrate/src/$n.lean"
      sha256sum "$B/h3-band-rehydrate/obj/$n.olean" > "$S/log/$n.reuse" ;;
   *)
      compile_one "$n" ;;
  esac
done < "$S/order"
compile_one Case3aLowInteger0925
INNER
