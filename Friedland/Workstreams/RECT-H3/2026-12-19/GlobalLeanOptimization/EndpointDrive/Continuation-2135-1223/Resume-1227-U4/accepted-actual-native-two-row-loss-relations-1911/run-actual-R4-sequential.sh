#!/bin/bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58; B="$R/restored-h3-1227"; D="$R/u4-1227/paper685-native-rational-geometry"; C="$D/actual-group-row-loss-R4-1911"
export PATH="$B/toolchain/lean-4.33.1-linux/bin:$PATH"; export LEAN_PATH="$C:$D/actual-group-row-primitives-R2-1908:$D/pivot-reconstruction-R2-1857:$R/u2-restore-1227/cold-27-literal-rank:$(cat "$B/standard-lean-path.txt")"
cd "$C"; printf '%s\n' "$LEAN_PATH" > physical.path;sha256sum *.lean > source.sha256
exec 9>>"$B/lean.lock";echo "actual pure 3 dependent group primitives FIFO $(date -Is)";flock -w 1200 -x 9 || { echo WAIT_NO_START; exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
while IFS= read -r M; do
  if test "$M" = U4OriginalAllGoodStageRowsAreIndependentlyPaidOverTheTrueEarlierRowSpanDec27;then
    sha256sum -c "$M.raw.sha256" || exit 2
    test "$(cat "$M.strict.exit")" = 0 || exit 2
    echo "strict already accepted; exact type/K only (no rebuild)"
  else
    { time timeout 150 lean -j1 -M3350 -DwarningAsError=true -o "$M.olean" "$M.lean"; } > "$M.strict.log" 2>&1;s=$?;echo "$s" > "$M.strict.exit";echo "$M $s";cat "$M.strict.log";if test "$s" != 0;then break;fi
    sha256sum "$M.olean"|tee "$M.raw.sha256"
  fi
  { time timeout 120 lean -j1 -M3350 -DwarningAsError=true "Audit$M.lean"; } > "$M.audit.log" 2>&1;s=$?;echo "$s" > "$M.audit.exit";cat "$M.audit.log";if test "$s" != 0;then break;fi
  python - "$M" <<'PY'
from pathlib import Path
import re,sys
for s in ['strict','audit']:
 f=sys.argv[1]+'.'+s+'.log';a=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',Path(f).read_text(),re.S);assert a
 for x in a:assert {v.strip() for v in x.split(',') if v.strip()}<= {'propext','Classical.choice','Quot.sound'},x
 print(f,'standard only')
PY
  s=$?;if test "$s" != 0;then break;fi
  { time timeout 150 leanchecker -v "$M"; } > "$M.K.log" 2>&1;s=$?;echo "$s" > "$M.K.exit";cat "$M.K.log";if test "$s" != 0;then break;fi
  echo "$M actual accepted $(date -Is)"|tee "$M.accepted"
done < units.txt
