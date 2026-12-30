#!/usr/bin/env bash
# SOURCE ONLY; one new actual common radial physical read only, no data generation.
set -euo pipefail
[ "${H3_R207_PHYSICAL_RADIAL_APPROVED:-}" = 1 ] && [ "$#" = 0 ] || { echo 'EXPLICIT R207 PHYSICAL RADIAL APPROVAL REQUIRED';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
F="$W/../h3-dot-fb-lead"
C="$W/../h3-dot-fa-window"
B="$W/../h3-dot-base-recovery/base"
D="$W/R5-r207-PhysicalReadsSource-2039"
P="$W/R5-r207-RadialPhysicalV1-2039"
Q="$W/R5-r207-RadialProductPilotV3-2039"
cd "$B/v";source env65.sh
cd "$W"
sha256sum -c FAR5PackedRectangularProductsV42039.PASS > /dev/null
sha256sum -c CheckFAR5PackedRectangularProductsV42039.PASS > /dev/null
sha256sum -c FAR5PackedRectLiteralV52039.PASS > /dev/null
sha256sum -c CheckFAR5PackedRectLiteralV52039.PASS > /dev/null
(cd "$Q";sha256sum -c R5Packedr207_radialRREF2039.PASS >/dev/null;sha256sum -c CheckR5Packedr207_radialRREF2039.PASS >/dev/null)
for h in FAR5ActualRadialRREFTable2039 FAR5LiteralIndexCertificatesV32039 FAR5PackedActualZModReadV22039;do
  sha256sum -c "$h.PASS" >/dev/null;sha256sum -c "Check$h.PASS" >/dev/null
done
m=R5ActualR207Radial2039
sha256sum -c <<SUMS
623760143839f364004b05ee0027c767a9ffcdb2a6bef705190ffd564ac6e442  $D/source_manifest.json
791b01493f4a3e43d1b4b7b35fb254abbbc932acbc33d1529ce40db2d559cce1  $D/$m.lean
8eedf5cdcc8a710378792a934670273b7f37441f268d9837f8031c5753fd7806  $W/Check$m.lean
b798ef1b813fa5f351f7195419df2a49034852cb9860b93fd64e01aa73d3f2de  $B/v/time65.py
SUMS
audit(){ python - "$1" "$2" <<'PY'
from pathlib import Path
import sys,re
s,l=map(lambda x:Path(x).read_text(),sys.argv[1:])
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',l)
expected=len(re.findall(r'^\s*#print axioms\s+',s,re.M))
found=list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",l,re.S))
assert len(found)==expected and expected>0
for m in found:
 if m.group(1):assert {x.strip() for x in m.group(1).split(',')}<={'propext','Classical.choice','Quot.sound'}
PY
}
(
flock -n -x 9 || { echo LOCK_BUSY;exit 21; }
deadline=$(( $(date +%s)+90 ))
remaining(){ local sec=$((deadline-$(date +%s))); ((sec>0)) || return 1; echo "$sec"; }
gate(){
  awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo
  test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722
}
gate
mkdir "$P";cp "$D/$m.lean" "$W/Check$m.lean" "$P"
cd "$P"
export LEAN_PATH="$P:$Q:$W:$F:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.strict.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1 || { cat "$m.strict.log";exit 1; }
cat "$m.strict.log";audit "$m.lean" "$m.strict.log"
gate
timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$m" > "$m.K.log" 2>&1 || { tail -20 "$m.K.log";exit 1; }
grep -Fx "replaying $m" "$m.K.log"
sha256sum "$m".{lean,olean,strict.log,strict.stats,K.log,K.stats} > "$m.PASS"
gate
t="Check$m"
timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$t.olean" "$t.lean" > "$t.log" 2>&1 || { cat "$t.log";exit 1; }
cat "$t.log";audit "$t.lean" "$t.log"
gate
timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$t" > "$t.K.log" 2>&1 || { tail -20 "$t.K.log";exit 1; }
grep -Fx "replaying $t" "$t.K.log"
sha256sum "$t".{lean,olean,stats,log,K.log,K.stats} > "$t.PASS"
echo 'ACTUAL original COMMON RADIAL PHYSICAL READ strict/K/type/typeK std3 only. Not owner/Part/GridSpan.'
) 9> "$W/../h3-dot-lean.lock"
