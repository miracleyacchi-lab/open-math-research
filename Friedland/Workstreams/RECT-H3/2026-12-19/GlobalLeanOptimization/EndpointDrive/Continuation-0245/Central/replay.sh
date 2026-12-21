#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd); B=$(cd "$W/../.." && pwd)
P="$B/h3-d8-official-prep-2232"
m="${1:?module}"; cd "$W"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
S="$W/obj:$B/h3-publish-0203/Central/obj:$B/h3-publish-0203/Geometry/obj:$B/h3-publish-0134/Central/obj:$B/h3-publish-0134/Geometry/obj:$B/h3-publish-0134/X1/obj:$B/h3-publish-0113/X1/obj:$B/h3-publish-0113/Audit/obj:$B/h3-publish-0113/Central/obj:$B/h3-publish-0027/Central/obj:$B/h3-publish-0005/Central/obj:$B/h3-publish-0005/Central/obj:$B/h3-publish-2342/Audit/obj:$B/h3-publish-2320/Audit/obj:$(cat "$B/h3-general-2320/STRICT-LEAN-PATH")"
K="$W/obj:$B/h3-publish-0203/Central/obj:$B/h3-publish-0203/Geometry/obj:$B/h3-publish-0134/Central/obj:$B/h3-publish-0134/Geometry/obj:$B/h3-publish-0134/X1/obj:$B/h3-publish-0113/X1/obj:$B/h3-publish-0113/Audit/obj:$B/h3-publish-0113/Central/obj:$B/h3-publish-0027/Central/obj:$B/h3-publish-0005/Central/obj:$B/h3-publish-0005/Central/obj:$B/h3-publish-2342/Audit/obj:$B/h3-publish-2320/Audit/obj:$(cat "$B/h3-general-2320/K-LEAN-PATH")"
C=$(date -u -d '2026-12-21 18:10:00' +%s)
export W B m S K C
q=$(( C-$(date +%s)-1 ))
((q>0)) || exit 4
((q<=135)) || q=135
T=$(date +%s.%N); export T
flock -E 75 -w "$q" "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
 set -euo pipefail
 cd "$W"
 f="log/$m.guard.tsv"
 printf "queued\t%s\n" "$T" > "$f"; printf "acquired\t%s\n" "$(date +%s.%N)" >> "$f"
 trap '"'"'printf "released\t%s\n" "$(date +%s.%N)" >> "$f"'"'"' EXIT
 awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
 LEAN_PATH="$S" python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R Source -o "obj/$m.olean" "Source/$m.lean" >"log/$m.strict" 2>&1
 python - "$m" <<'"'"'PY'"'"'
from pathlib import Path
import re,sys
s=Path("log/"+sys.argv[1]+".strict").read_text()
x=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert x and all(set(filter(None,y.replace("\n","").replace(" ","").split(","))) <= {"propext","Classical.choice","Quot.sound"} for y in x), s
PY
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.strict"; then exit 1; fi
 LEAN_PATH="$K" python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"log/$m.kernel" 2>&1
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.kernel"; then exit 1; fi
 sha256sum "Source/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"
 cat "log/$m.strict" "log/$m.kernel"
'
