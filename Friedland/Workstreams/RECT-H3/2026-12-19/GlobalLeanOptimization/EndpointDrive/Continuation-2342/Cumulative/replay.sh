#!/usr/bin/env bash
set -euo pipefail
B=${1:?}; S=$(cd "$(dirname "$0")" && pwd); m=OfficialMixedD2Literal2342
export B S m
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
printf "queued\t%s\n" "$(date +%s.%N)" > "$S/log/$m.guard.tsv"
flock -E 75 -w 20 "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
set -euo pipefail
cd "$S"
printf "entered\t%s\n" "$(date +%s.%N)" >> "log/$m.guard.tsv"
trap '"'"'printf "left\t%s\n" "$(date +%s.%N)" >> "log/$m.guard.tsv"'"'"' EXIT
awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
export LEAN_PATH="$S/obj:$(cat STRICT-COMBINED-PATH)"
timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -R Source -o "obj/$m.olean" "Source/$m.lean" >"log/$m.strict" 2>&1
cat "log/$m.strict"
python3 -c '"'"'import re,sys
s=open(sys.argv[1]).read(); xs=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert xs and all(set(x.replace("\n","").replace(" ","").split(","))<={"propext","Classical.choice","Quot.sound"} for x in xs)'"'"' "log/$m.strict"
export LEAN_PATH="$S/obj:$(cat K-COMBINED-PATH)"
timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$m" >"log/$m.kernel" 2>&1
cat "log/$m.kernel"
sha256sum "Source/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" >"log/$m.accepted"
'
