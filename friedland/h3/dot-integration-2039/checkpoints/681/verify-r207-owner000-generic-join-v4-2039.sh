#!/usr/bin/env bash
# SOURCE ONLY; one new actual owner000 physical read only, no data generation.
set -euo pipefail
[ "${H3_R207_OWNER000_GENERIC_JOIN_APPROVED:-}" = 1 ] && [ "$#" = 0 ] || { echo 'EXPLICIT R207 PHYSICAL OWNER000 APPROVAL REQUIRED';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
F="$W/../h3-dot-fb-lead"
C="$W/../h3-dot-fa-window"
B="$W/../h3-dot-base-recovery/base"
D="$W/R5-r207-Owner000GenericJoinV4Source-2039"
P="$W/R5-r207-Owner000PhysicalGenericV4-2039"
Q="$W/R5-r207-RadialProductPilotV3-2039"
R="$W/R5-r207-PhysicalRadialJoinV5-2039"
O="$W/R5-r207-Owner000ProductBundleActual-2039"
U="$W/R5-r207-Owner000PureSplitSource-2039"
U0="$W/R5-r207-RadialPureSplitV4-2039"
V0="$W/R5-r207-RadialPureBackwardFromForwardV4Source-2039"
S0="$W/R5-r207-RadialPhysicalSplitV2-2039"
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
(cd "$R";sha256sum -c R5ActualR207Radial2039.PASS >/dev/null;sha256sum -c CheckR5ActualR207Radial2039.PASS >/dev/null)
(cd "$O";sha256sum -c R5R207Owner000Bundle2039.PASS >/dev/null;sha256sum -c CheckR5R207Owner000Bundle2039.PASS >/dev/null)
(cd "$U";for z in R5ActualR207Owner000PureData2039 R5ActualR207Owner000PureChunk002039 R5ActualR207Owner000PureChunk062039 R5ActualR207Owner000PureChunk122039 R5ActualR207Owner000PureChunk182039 R5ActualR207Owner000PureChunk242039 R5ActualR207Owner000PureChunk302039 R5ActualR207Owner000PureValid2039;do
sha256sum -c "$z.PASS" >/dev/null;sha256sum -c "Check$z.PASS" >/dev/null;done)
for z in FAR5OriginalArmNatReadGeneric2039 FAR5ActualSelectedArmNatReadGenericV22039;do
sha256sum -c "$z.PASS" >/dev/null;sha256sum -c "Check$z.PASS" >/dev/null;done
m=R5ActualR207Owner0002039
sha256sum -c <<SUMS
0ee0adf438521fba5196ad5427e446fc3344c147267f9142f84445459ec20b73  $D/manifest.json
3be832e33466fe497b93b68043e821817f9ed2ad739d9d8e05d01adf96b13769  $D/$m.lean
f5d5915fd207ba422d746e972a73fcca560c0a01dab96073f281160a727b6182  $D/Check$m.lean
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
mkdir "$P";cp "$D/$m.lean" "$D/Check$m.lean" "$P"
cd "$P"
export LEAN_PATH="$P:$Q:$R:$O:$U:$U0:$V0:$S0:$W:$F:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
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
echo 'ACTUAL owner000 dedicated-only physical selected arm and exact P4 A mix strict/K/type/typeK std3 only. Not Part/GridSpan.'
) 9> "$W/../h3-dot-lean.lock"
