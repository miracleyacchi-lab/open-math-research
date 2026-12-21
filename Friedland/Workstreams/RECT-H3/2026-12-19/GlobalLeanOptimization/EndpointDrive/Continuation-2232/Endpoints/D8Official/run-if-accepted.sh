#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd); B=$(cd "$W/.." && pwd)
P="$B/h3-publish-2232/PaperD8"
O="$B/h3-general-2232"
C=$(date -u -d '2026-12-21 13:45:00' +%s)
m=OfficialAfterBalancedD8Paper2232
mkdir -p "$W/obj" "$W/log"
python "$W/materialize-delta.py"
while [[ ! -s "$P/log/D8Blocks2232.accepted" || ! -s "$P/log/D8Plateau2232.accepted" ]]; do
 (( $(date +%s) < C )) || exit 4
 sleep 1
done
(cd "$O"; sha256sum -c --quiet OfficialBalancedQuotas2232.accepted)
(cd "$P"; sha256sum -c --quiet log/D8Blocks2232.accepted; sha256sum -c --quiet log/D8Plateau2232.accepted)
python "$W/materialize-delta.py" --final
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
STRICT_PATH="$W/obj:$W/delta-regular:$(cat "$O/STRICT-LEAN-PATH")"
KPATH="$W/obj:$W/delta-regular:$(cat "$O/K-LEAN-PATH")"
export B W C m STRICT_PATH KPATH
cd "$B/h3-restored-v4"
T=$(date +%s.%N); export T
q=$(( C-$(date +%s)-1 ))
((q>0)) || exit 4
((q<=135)) || q=135
flock -E 75 -w "$q" "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
 set -euo pipefail
 cd "$W"
 f="log/$m.guard.tsv"
 printf "queued\t%s\n" "$T" > "$f"; printf "acquired\t%s\n" "$(date +%s.%N)" >> "$f"
 trap '"'"'printf "released\t%s\n" "$(date +%s.%N)" >> "$f"'"'"' EXIT
 (( $(date +%s) < C )) || exit 4
 awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
 export LEAN_PATH="$STRICT_PATH"
 python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 22 lean -j1 -M3350 -DwarningAsError=true -R "$W" -o "obj/$m.olean" "$m.lean" >"log/$m.strict" 2>&1
 grep -q "depends on axioms: \[propext, Classical.choice, Quot.sound\]" "log/$m.strict" ||
 python - "$m" <<'"'"'PY'"'"'
from pathlib import Path
import re,sys
s=Path("log/"+sys.argv[1]+".strict").read_text()
x=re.search(r"depends on axioms: \[([^\]]+)\]",s)
assert x and set(x[1].replace("\n","").replace(" ","").split(","))=={"propext","Classical.choice","Quot.sound"}
PY
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.strict"; then exit 1; fi
 export LEAN_PATH="$KPATH"
 python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"log/$m.kernel" 2>&1
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.kernel"; then exit 1; fi
 sha256sum "$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"
 cat "log/$m.strict" "log/$m.kernel"
'
F="$B/h3-publish-2232/Endpoints/D8Official"
mkdir -p "$F"/{Source,obj,log}
cp "$W/$m.lean" "$F/Source/"
cp "$W/obj/$m.olean" "$F/obj/"
cp "$W/log/$m."{strict,kernel,guard.tsv} "$F/log/"
cp "$W"/{README.md,PREP-PINS,DELTA-REGULAR.tsv,run-if-accepted.sh,materialize-delta.py} "$F/"
(cd "$F"; sha256sum "Source/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"; sha256sum Source/* obj/* log/* *.md *.tsv PREP-PINS *.sh *.py > SHA256SUMS; sha256sum SHA256SUMS)
