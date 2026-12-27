#!/usr/bin/env bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58;B="$R/restored-h3-1227";D="$R/u4-1227/paper685-native-rational-geometry/remote-true-2d-1846";C="$D/cold-source"
M=U4V24OriginalTwoDimensionalInternalBlockHasExactlyTheNativeGroupCellParameterUpperBoundDec27R2
N=U4ActualTwoDimensionalOriginalOwnerNormalizesOneExactNonzeroFreeCellForTrueSharedProjectiveParameterCountDec27
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH";export LEAN_PATH="$C:$(cat "$B/standard-lean-path.txt")"
cd "$C";test ! -e "$M.olean";test ! -e "$N.olean"
exec 9>>"$B/lean.lock";echo "one tiny pure owner core cold and native free normalization ticket $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual pure cold/next start $(date -Is)"
set +e
for m in "$M" "$N";do
 { time timeout 150 lean -j1 -M3350 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$D/$m.strict.log" 2>&1
 s=$?;echo "$s" > "$D/$m.strict.exit";echo "$m strict=$s";if test "$s" -ne 0;then tail -70 "$D/$m.strict.log";exit "$s";fi
 sha256sum "$m.olean"|tee "$D/$m.raw.sha256"
 if test "$m" = "$M";then echo "b84534e51e1a4bf5551b7bc359009b59c65db80e176d59040bbc8df3678918e8  $M.olean"|sha256sum -c - || exit 2;fi
 { time timeout 120 lean -j1 -M3350 -DwarningAsError=true "Audit$m.lean"; } > "$D/$m.audit.log" 2>&1
 s=$?;echo "$s" > "$D/$m.audit.exit";echo "$m exact=$s";if test "$s" -ne 0;then tail -70 "$D/$m.audit.log";exit "$s";fi
 python - "$D/$m.strict.log" "$D/$m.audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
 s=$?;test "$s" = 0 || exit "$s"
 { time timeout 150 leanchecker -v "$m"; } > "$D/$m.K.log" 2>&1
 s=$?;echo "$s" > "$D/$m.K.exit";echo "$m independent=$s";if test "$s" -ne 0;then tail -70 "$D/$m.K.log";exit "$s";fi
 tail -4 "$D/$m.strict.log";tail -4 "$D/$m.audit.log";tail -5 "$D/$m.K.log"
 echo "$m actual accepted $(date -Is)"|tee "$D/$m.accepted"
done
