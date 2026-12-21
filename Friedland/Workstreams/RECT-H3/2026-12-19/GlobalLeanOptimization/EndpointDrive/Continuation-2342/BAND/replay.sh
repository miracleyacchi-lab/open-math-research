#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; S=$(dirname "$(realpath "$0")"); shift
# After the second half, join both accepted halves to the canonical U in
# the same normal lease; the pair still has individual strict/kernel caps.
if [[ $# == 2 && -f "$S/AUTO-JOIN" && "$1" =~ ^BandFolded([0-9]+)To([0-9]+)Mark6To121703$ ]]; then
  r="${BASH_REMATCH[1]}"; u="${BASH_REMATCH[2]}"
  if [[ -s "$S/log/BandFolded${r}To${u}Mark0To61703Entry.accepted" || -s "$B/h3-publish-2320/BAND/log/BandFolded${r}To${u}Mark0To61703Entry.accepted" ]]; then
    set -- "$@" "BandRows${r}To${u}1703"
  fi
fi
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="/tmp/h3-case3a-odd-0959/obj:/tmp/h3-case3a-two-0941/obj:$B/h3-third-legacy-exact/obj:/tmp/h3-case3a-divisible-0925/obj:$B/h3-publish-1312/Diagnostic/PackedBound/obj:$B/h3-publish-1248/Diagnostic/D8FixedTrace/obj:/tmp/h3-d8-1104/scope-obj:$S/obj:$B/h3-publish-2320/BAND/obj:$B/h3-publish-2258/BAND/obj:$B/h3-publish-2232/BAND/obj:$B/h3-publish-2123/BAND/obj:$B/h3-publish-2018/BAND/obj:$B/h3-publish-1920/BAND/obj:$B/h3-publish-1854/BAND/obj:$B/h3-publish-1828/BAND/obj:$B/h3-publish-1828/D8Mixed/obj:$B/h3-publish-1759/BAND/obj:$B/h3-publish-1732/BAND/obj:$B/h3-publish-1703/BAND/obj:$B/h3-publish-1624/BAND/obj:$B/h3-publish-1552/Mixed/obj:$B/h3-publish-1552/MixedPilot/obj:$B/h3-publish-1552/BAND/obj:$B/h3-publish-1552/Endpoints/obj:$B/h3-publish-1104/Verified/CurrentOfficial:$B/h3-publish-1522/D8/obj:$B/h3-publish-1552/D8/obj:$B/h3-publish-1522/BAND/obj:$B/h3-publish-1522/Arms/obj:$B/h3-publish-1522/Mixed/obj:$B/h3-publish-1422/BAND/Verified/FixedGaleMod:$B/h3-publish-1422/BAND/Verified/GaleGlue:$B/h3-publish-1445/CoordinateCandidate/obj:$B/h3-band-1200/accepted/NormalizedReadback:$B/h3-publish-1422/D8ArmNorm/obj:$B/h3-publish-1422/D8Relation/obj:$B/h3-publish-1422/D8Factor/obj:/tmp/h3-d8-local-1159/obj:/tmp/h3-d8-actual-1139/obj:/tmp/h3-d8-terminal-1116/obj:/tmp/h3-d8-1104/obj:$B/h3-fivecore-poles/obj:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj"
export B S
cd "$B/h3-restored-v4"
lake env flock -E 75 -w 135 "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
  set -euo pipefail
  cd "$S"
  if [[ -f "$S/CHECKPOINT-CUTOFF" ]] && [[ "$(date +%s)" -ge "$(cat "$S/CHECKPOINT-CUTOFF")" ]]; then exit 4; fi
  for n in "$@"; do
    if [[ -s log/$n.accepted ]]; then sha256sum -c --quiet "log/$n.accepted"; continue; fi
    awk "/^MemAvailable:/ {print \$2; exit}" /proc/meminfo > "log/$n.mem"
    test "$(cat "log/$n.mem")" -ge 4450000
    timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "obj/$n.olean" "$n.lean" > "log/$n.strict" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$n.strict"; then exit 1; fi
    timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$n" > "log/$n.kernel" 2>&1
    if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$n.kernel"; then exit 1; fi
    sha256sum "$n.lean" "obj/$n.olean" "log/$n.strict" "log/$n.kernel" > "log/$n.accepted"
    cat "log/$n.strict" "log/$n.kernel"
  done
' _ "$@"
