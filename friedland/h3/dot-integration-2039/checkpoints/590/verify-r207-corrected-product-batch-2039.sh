#!/usr/bin/env bash
# SOURCE ONLY bounded stage; exact corrected source manifest and named
# previously-unverified product modules. No source generation/rank.
set -euo pipefail
[ "${H3_R207_PRODUCT_BATCH_APPROVED:-}" = 1 ] && [ "$#" -ge 3 ] || { echo 'explicit batch approval, corrected directory, manifest SHA, module(s)';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
F="$W/../h3-dot-fb-lead"
C="$W/../h3-dot-fa-window"
B="$W/../h3-dot-base-recovery/base"
P="$W/R5-r207-RadialProductPilotV3-2039"
D="$(realpath "$1")";manifestSHA="$2";shift 2
[[ "$D" = "$W/"* ]] || { echo 'only workspace corrected source directory';exit 20; }
cd "$B/v";source env65.sh
cd "$W"
sha256sum -c FAR5PackedRectangularProductsV42039.PASS >/dev/null
sha256sum -c CheckFAR5PackedRectangularProductsV42039.PASS >/dev/null
sha256sum -c FAR5PackedRectLiteralV52039.PASS >/dev/null
sha256sum -c CheckFAR5PackedRectLiteralV52039.PASS >/dev/null
(cd "$P";sha256sum -c R5Packedr207_radialRREF2039.PASS >/dev/null;sha256sum -c CheckR5Packedr207_radialRREF2039.PASS >/dev/null)
python - "$D" "$manifestSHA" "$@" <<'PY'
from pathlib import Path as P
import hashlib,json,sys,re
d=P(sys.argv[1]);h=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
assert h(d/'manifest.json')==sys.argv[2]
M=json.loads((d/'manifest.json').read_text());ms=sys.argv[3:]
assert len(ms)==len(set(ms)) and all(re.match(r'^R5Packedr207_\w+2039$',m) for m in ms)
assert M['pilotSourceSHA']=='abfce48b6305bcf6578338f8a6cdc3eb78e21fb5253726361dd83360526918d4'
for m in ms:
 p=d/(m+'.lean');assert h(p)==M['modules'][p.name]['newSHA']
 assert not (d/(m+'.strict.log')).exists() and not (d/(m+'.PASS')).exists(),m
PY
audit(){ python - "$1" "$2" <<'PY'
from pathlib import Path
import sys,re
s,l=map(lambda x:Path(x).read_text(),sys.argv[1:])
assert not re.search(r'error:|sorryAx|Lean\.ofReduceBool',l)
found=list(re.finditer(r"depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms",l,re.S))
assert len(found)==len(re.findall(r'^\s*#print axioms\s+',s,re.M)) and len(found)>0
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
cd "$D"
export LEAN_PATH="$D:$P:$W:$F:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
for m in "$@";do
  gate
  t=Check$m
  test ! -e "$t.lean"
  printf 'import %s\nopen FACombo.R5.%s\n#check data_valid\n#print axioms data_valid\n#check data_sound\n#print axioms data_sound\n' "$m" "$m" > "$t.lean"
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.strict.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1 || { cat "$m.strict.log";exit 1; }
  cat "$m.strict.log";audit "$m.lean" "$m.strict.log"
  gate
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$m" > "$m.K.log" 2>&1 || { tail -20 "$m.K.log";exit 1; }
  grep -Fx "replaying $m" "$m.K.log"
  sha256sum "$m".{lean,olean,strict.log,strict.stats,K.log,K.stats} > "$m.PASS"
  gate
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$t.olean" "$t.lean" > "$t.log" 2>&1 || { cat "$t.log";exit 1; }
  cat "$t.log";audit "$t.lean" "$t.log"
  gate
  timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$t" > "$t.K.log" 2>&1 || { tail -20 "$t.K.log";exit 1; }
  grep -Fx "replaying $t" "$t.K.log"
  sha256sum "$t".{lean,olean,stats,log,K.log,K.stats} > "$t.PASS"
  echo "ACTUAL packed product only strict/K/type/typeK PASS $m"
done
) 9> "$W/../h3-dot-lean.lock"
