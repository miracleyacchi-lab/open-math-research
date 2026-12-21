#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd); B=$(cd "$W/.." && pwd)
m=OfficialAfterBalancedD8Paper2232
C=$(date -u -d '2026-12-21 13:48:00' +%s)
cd "$W"
sha256sum -c --quiet "log/$m.strict-locked.sha256"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$W/obj:$W/merged-k-regular"
export W B m C
T=$(date +%s.%N); export T
q=$((C-$(date +%s)-1)); ((q>0)) || exit 4; ((q<=135)) || q=135
flock -E 75 -w "$q" "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
 set -euo pipefail
 cd "$W"
 f="log/$m.K3.guard.tsv"
 printf "queued\t%s\n" "$T" > "$f"; printf "acquired\t%s\n" "$(date +%s.%N)" >> "$f"
 trap '"'"'printf "released\t%s\n" "$(date +%s.%N)" >> "$f"'"'"' EXIT
 (( $(date +%s) < C )) || exit 4
 awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
 sha256sum -c --quiet "log/$m.strict-locked.sha256"
 python3 "$B/h3-g9-third-exact/run-process-metrics.py" timeout 17 leanchecker -v "$m" >"log/$m.kernel" 2>&1
 if grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.kernel"; then exit 1; fi
 sha256sum "$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"
 cat "log/$m.strict" "log/$m.kernel"
'
F="$B/h3-publish-2232/Endpoints/D8Official"
mkdir -p "$F"/{Source,obj,log}
cp "$W/$m.lean" "$F/Source/"
cp "$W/obj/$m.olean" "$F/obj/"
cp "$W/log/$m."{strict,kernel,guard.tsv,K1.missing-prefix.diagnostic,K2.prefix-shadow.diagnostic,K2.guard.tsv,K3.guard.tsv,strict-locked.sha256} "$F/log/"
cp "$W"/{PREP-PINS,DELTA-REGULAR.tsv,K-ONLY-REGULAR.tsv,STATIC-PATH-AUDIT.tsv,MERGED-K-PROVENANCE.tsv,audit-path.py,run-if-accepted.sh,replay-k-only.sh,replay-k3.sh,materialize-delta.py,merge-k-regular.py} "$F/"
cp "$W/README.md" "$F/PREPARATION.md"
(cd "$F"; sha256sum "Source/$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"; sha256sum Source/* obj/* log/* *.md *.tsv PREP-PINS *.sh *.py > SHA256SUMS; sha256sum SHA256SUMS)
