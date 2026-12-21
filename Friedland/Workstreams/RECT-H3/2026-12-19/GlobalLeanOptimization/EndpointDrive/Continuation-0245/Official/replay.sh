#!/usr/bin/env bash
# Preserve P35's accepted cumulative import order. Native G29 adds only
# its separate accepted closure, after the old root's own path.
set -euo pipefail
B=$1; m=$2; S=$(dirname "$(realpath "$0")")
cd "$S"
if [[ -s "log/$m.accepted" ]]; then sha256sum -c --quiet "log/$m.accepted"; exit; fi
G="$B/h3-publish-0203/Cyclic"
case "$m" in
  OfficialD242772AfterP370203)
    (cd "$B/h3-publish-0203/Official"; sha256sum -c --quiet log/OfficialD2AfterG290203.accepted)
    (cd "$B/h3-d2-0245"; sha256sum -c --quiet GF5ShardF42772Grid.accepted) ;;
  PublicH3Shape0245) ;;
  *) exit 2 ;;
esac
P="$B/h3-publish-0027/Endpoints"
(cd "$P"; sha256sum -c --quiet log/OfficialBandAfterP340027.accepted)
D="$B/h3-publish-0027/BAND"
path_from(){
  python3 - "$B" "$1" <<'PY'
from pathlib import Path
import sys
base,d=sys.argv[1:]
s=next(l for l in (Path(d)/'replay.sh').read_text().splitlines() if l.startswith('export LEAN_PATH='))
print(s.split('"',2)[1].replace('$B',base).replace('$S',d))
PY
}
BIO=$(path_from "$D")
G29=$(path_from "$G")
PREFIX="$P/obj:$B/h3-publish-0005/General/P33:$B/h3-publish-0005/General/Verified:$B/h3-d2-0027:$B/h3-d2-0005:$B/h3-publish-2342/Cumulative/obj"
SP="$S/obj:$B/h3-publish-0203/Official/obj:$G/obj:$B/h3-publish-0113/Audit/obj:$PREFIX:$(cat "$B/h3-publish-2342/Cumulative/STRICT-COMBINED-PATH"):$BIO:$G29"
KP="$S/obj:$B/h3-publish-0203/Official/obj:$G/obj:$B/h3-publish-0113/Audit/obj:$PREFIX:$(cat "$B/h3-publish-2342/Cumulative/K-COMBINED-PATH"):$BIO:$G29"
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
SP="$SP:$B/h3-d2-0245:$(cat "$B/h3-d2-0245/STRICT-LEAN-PATH")"
KP="$KP:$B/h3-d2-0245:$(cat "$B/h3-d2-0245/K-LEAN-PATH")"
C=${ENDPOINT_CUTOFF_EPOCH:-$(date -u -d "2026-12-21 18:10:00" +%s)}
Q=$(( C-$(date +%s)-1 )); ((Q>0)) || exit 4; ((Q<=135)) || Q=135
T=$(date +%s.%N); QFILE="$S/log/guard-$m-$T.tsv"
printf 'queued\t%s\t%s\n' "$T" "$m" > "$QFILE"
export B S m SP KP C QFILE
flock -E 75 -w "$Q" "$B/h3-recovery-tools/lean.lock" timeout 41 bash -c '
 set -euo pipefail
 cd "$S"
 printf "entered\t%s\n" "$(date +%s.%N)" >> "$QFILE"
 trap '"'"'printf "left\t%s\n" "$(date +%s.%N)" >> "$QFILE"'"'"' EXIT
 [[ "$(date +%s)" -lt "$C" ]]
 awk '"'"'/^MemAvailable:/ {found=1; if($2<4450000)bad=1} END{exit !found||bad}'"'"' /proc/meminfo
 LEAN_PATH="$SP" timeout 22 python3 "$B/h3-g9-third-exact/run-process-metrics.py" lean -j1 -M3350 -DwarningAsError=true -o "obj/$m.olean" "$m.lean" > "log/$m.strict" 2>&1
 python3 - "$m" <<'"'"'PY'"'"'
from pathlib import Path
import re,sys
s=Path("log/"+sys.argv[1]+".strict").read_text()
xs=re.findall(r"depends on axioms: \[([^\]]*)\]",s)
assert (xs or "does not depend on any axioms" in s) and all(set(filter(None,re.sub(r"\s+","",x).split(","))) <= {"propext","Classical.choice","Quot.sound"} for x in xs), s
PY
 LEAN_PATH="$KP" timeout 17 python3 "$B/h3-g9-third-exact/run-process-metrics.py" leanchecker -v "$m" > "log/$m.kernel" 2>&1
 ! grep -E "sorryAx|Lean.ofReduceBool|native_decide|exit.: [1-9]" "log/$m.kernel"
 sha256sum "$m.lean" "obj/$m.olean" "log/$m.strict" "log/$m.kernel" > "log/$m.accepted"
 cat "log/$m.strict" "log/$m.kernel"
'
