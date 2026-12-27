#!/usr/bin/env bash
set -eu
R=/workspace/scratch/2ad3bf610b58;W="$R/u4-1227";D="$W/external-high-near-square-parity-minimal";base="$R/restored-h3-1227";m="$1"
case "$m" in
U4OriginalNearSquareLossBudgetExactEveryFourthScopeDec27|U4OriginalNearSquareSmall150ExactLossesDec27|U4OriginalNearSquarePhysicalParityGridDec27|U4OriginalNearSquareParityCycleDec27|U4OriginalNearSquareTwoPhysicalPrefixesDec27|U4OriginalNearSquareParityExactEveryFourthScopeDec27|U4OriginalNearSquareUnboundedOriginalInnerDec27|U4OriginalNearSquareRoundedSlicesDec27|U4OriginalNearSquareTwoBillsPhysicalSliceGridDec27|U4OriginalExactTwoGeometriesAtEveryActualScopeByOnlyOneCandidateEachDec27|U4OriginalLossGeometryExtendsToSixteenAxisRatiosDec27|U4OriginalParityGeometryExtendsToSixteenAxisRatiosDec27|U4OriginalSliceEveryNativeCertificateExactlyOneMinimalDenominatorDec27|U4OriginalParityEveryNativeCertificateExactlyOneMaximalDeficitDec27|U4OriginalBothPhysicalModesRequireOneExtraSliceUnitAtEvenLAndOddDeficitDec27|U4OriginalV24BothGenuinePhysicalParityAndSliceModesOnTheActualTwoPrefixesDec27|U4OriginalBothNativeModesExactOneChoiceEachActualScopeAndNecessaryParityDec27R2) ;;
*) echo invalid_module;exit 64;;
esac
export PATH="$base/toolchain/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$(cat "$D/physical.path")"
cd "$D/source";test ! -e "$m.olean";test ! -e "$D/logs/$m.strict.log"
exec 9>>"$base/lean.lock"
echo "one original near-square physical proof FIFO $(date -Is)"
flock -w 1200 -x 9 || { echo WAIT_NO_START;exit 75; }
awk '/^MemAvailable:/{exit !($2>=7500000)}' /proc/meminfo || { echo MEM_NO_START;exit 75; }
echo "actual start $(date -Is)"
set +e
{ time timeout 150 lean -j1 -M6000 -DwarningAsError=true -o "$m.olean" "$m.lean"; } > "$D/logs/$m.strict.log" 2>&1
s=$?;echo "$s" > "$D/logs/$m.strict.exit";echo strict=$s;if test "$s" -ne 0;then tail -80 "$D/logs/$m.strict.log";exit "$s";fi
sha256sum "$m.olean"|tee "$D/logs/$m.raw.sha256"
{ time timeout 120 lean -j1 -M6000 -DwarningAsError=true "Audit$m.lean"; } > "$D/logs/$m.audit.log" 2>&1
s=$?;echo "$s" > "$D/logs/$m.audit.exit";echo exact=$s;if test "$s" -ne 0;then tail -70 "$D/logs/$m.audit.log";exit "$s";fi
python - "$D/logs/$m.strict.log" "$D/logs/$m.audit.log" <<'PY'
from pathlib import Path
import sys,re
for p in sys.argv[1:]:
 a=re.findall(r"depends on axioms:\s*\[([^\]]*)\]",Path(p).read_text(),re.S);assert a
 for x in a: assert set(v.strip() for v in x.split(',') if v.strip())<={"propext","Classical.choice","Quot.sound"},x
 print(p,'standard only',len(a))
PY
s=$?;test "$s" = 0 || exit "$s"
{ time timeout 180 leanchecker -v "$m"; } > "$D/logs/$m.K.log" 2>&1
s=$?;echo "$s" > "$D/logs/$m.K.exit";echo independent=$s;if test "$s" -ne 0;then tail -70 "$D/logs/$m.K.log";exit "$s";fi
tail -7 "$D/logs/$m.strict.log";tail -7 "$D/logs/$m.audit.log";tail -5 "$D/logs/$m.K.log"
