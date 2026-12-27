#!/usr/bin/env bash
# One parent-authorized FIFO short source with strict / exact-type / independent K.
set -eu
R=/workspace/scratch/2ad3bf610b58
base="$R/restored-h3-1227";work="$R/u4-1227";U="$R/h3-recovery-1227/u5-port-join/low192";F="$R/finite-high-1227/fc16";D="$work/external-midwidth-minimal"
m=U4MiddleTwoOriginalWholeGridDec27
case "$m" in
U4Seats100OriginalPacketsAndSizesDec27|U4Seats100OriginalDonorsAndAuthenticDec27|U4Seats100OriginalPhysicalGridDec27|U4OriginalCut100PhysicalDec27|U4OriginalMidFourAllWidthDec27|U4OriginalInitialFourWholeGridDec27|U4MiddleTwoOriginalArithmeticDec27|U4MiddleTwoOriginalWholeGridDec27) ;;
*) echo INVALID_MODULE;exit 64;;
esac
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$work/remote-paid27-seventh-accepted/extracted/object:$work/remote-paid27-fifth-accepted/extracted/object:$work/remote-paid27-fourth-accepted/extracted/object:$work/remote-paid27-third-accepted/extracted/object:$work/remote-paid27-second-accepted/extracted/object:$work/remote-paid27-first-accepted/extracted/object:$D:$U/source-metadata:$U/cached-physical:$U:$(cat "$F/cold-complete16-and-actual-universal-FC-dec27/physical.path"):$(cat "$R/h3-recovery-1227/recovered-root-physical.path")"
cd "$D"
if test -f "$m.olean" && grep -q "$m.olean" "$work/logs/$m.K.log" 2>/dev/null;then
  echo ACCEPTED_SKIP;exit 0
fi
if test -e "$work/logs/$m.strict.log";then
  echo EXISTING_ATTEMPT_MUST_BE_CLASSIFIED_DO_NOT_OVERWRITE;exit 65
fi
exec 9>>"$base/lean.lock"
echo "one FIFO ticket $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_TIMEOUT_NOT_STARTED;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEMORY_NOT_STARTED;exit 75; }
printf '%s\n' "$(date -Is)" > "$work/logs/$m.actual-start"
echo "actual start: $(date '+%F %T %Z')"
printf '%s\n' "$LEAN_PATH" > "$work/logs/$m.physical.path"
set +e
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$work/logs/$m.strict.log" 2>&1
s=$?
echo "$s" > "$work/logs/$m.strict.exit"
echo strict=$s
if test "$s" -ne 0;then tail -70 "$work/logs/$m.strict.log";exit "$s";fi
python - "$work/logs/$m.strict.log" <<'VERIFY'
from pathlib import Path
import re,sys
a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(sys.argv[1]).read_text(),re.S)
for x in a: assert set(v.strip() for v in x.split(',') if v.strip()) <= {"propext","Classical.choice","Quot.sound"},x
VERIFY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } > "$work/logs/$m.audit.log" 2>&1
s=$?
echo "$s" > "$work/logs/$m.audit.exit"
echo exact=$s
if test "$s" -ne 0;then tail -70 "$work/logs/$m.audit.log";exit "$s";fi
python - "$work/logs/$m.audit.log" <<'VERIFY'
from pathlib import Path
import re,sys
a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(sys.argv[1]).read_text(),re.S)
for x in a: assert set(v.strip() for v in x.split(',') if v.strip()) <= {"propext","Classical.choice","Quot.sound"},x
VERIFY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 150 leanchecker -v "$m"; } > "$work/logs/$m.K.log" 2>&1
s=$?
echo "$s" > "$work/logs/$m.K.exit"
echo independent=$s
if test "$s" -ne 0;then tail -70 "$work/logs/$m.K.log";exit "$s";fi
sha256sum "$m.olean" | tee -a "$work/logs/$m.K.log"
tail -20 "$work/logs/$m.strict.log"
tail -5 "$work/logs/$m.K.log"
