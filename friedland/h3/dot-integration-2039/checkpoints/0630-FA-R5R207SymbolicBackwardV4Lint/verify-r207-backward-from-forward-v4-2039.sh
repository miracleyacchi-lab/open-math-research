#!/usr/bin/env bash
# SOURCE ONLY bounded exact proof stages after radial V1 memory failure.
set -euo pipefail
[ "${H3_R207_BACKWARD_FROM_FORWARD_APPROVED:-}" = 1 ] && [ "$#" -ge 1 ] || { echo 'explicit pure split approval and exact modules required';exit 20; }
W=/workspace/scratch/2ad3bf610b58/h3-dot-fa-lead
F="$W/../h3-dot-fb-lead"
C="$W/../h3-dot-fa-window"
B="$W/../h3-dot-base-recovery/base"
Q="$W/R5-r207-RadialProductPilotV3-2039"
D="$W/R5-r207-RadialPureBackwardFromForwardV4Source-2039"
U="$W/R5-r207-RadialPureSplitV4-2039"
P0="$W/R5-r207-RadialPhysicalSplitV2-2039"
cd "$B/v";source env65.sh
cd "$W"
for h in FAR5ActualRadialRREFTable2039 FAR5ActualMarkDataV22039 FAR5LiteralIndexCertificatesV32039 FAR5PackedActualRowIdentificationV22039 FAR5PackedActualZModReadV22039;do
sha256sum -c "$h.PASS" >/dev/null;sha256sum -c "Check$h.PASS" >/dev/null;done
(cd "$Q";sha256sum -c R5Packedr207_radialRREF2039.PASS >/dev/null;sha256sum -c CheckR5Packedr207_radialRREF2039.PASS >/dev/null)
(cd "$P0";sha256sum -c R5ActualR207Prime2039.PASS >/dev/null;sha256sum -c CheckR5ActualR207Prime2039.PASS >/dev/null)
(cd "$U";for h in R5ActualR207PureCellData2039 R5ActualR207PureCellForwardBound2039 R5ActualR207PureCellForwardInverse2039;do sha256sum -c "$h.PASS" >/dev/null;sha256sum -c "Check$h.PASS" >/dev/null;done)
python - "$D" "$@" <<'PY'
from pathlib import Path as P
import hashlib,json,sys,subprocess
d=P(sys.argv[1]);h=lambda p:hashlib.sha256(P(p).read_bytes()).hexdigest()
mp=d/'verification_manifest.json'
assert h(mp)=='bc669a6fffaa919bc45d7db25d476537eecb79a6894809bd7c3c2817939b3d13'
M=json.loads(mp.read_text())
for x in M['external'].values():assert h(x['path'])==x['sha256']
ms=sys.argv[2:];assert len(ms)==len(set(ms))
seen=set()
for m in ms:
 x=M['modules'][m];assert h(d/(m+'.lean'))==x['sourceSHA'] and h(d/('Check'+m+'.lean'))==x['checkSHA']
 assert not (d/(m+'.strict.log')).exists() and not (d/(m+'.PASS')).exists(),m
 for l in (d/(m+'.lean')).read_text().splitlines():
  if not l.startswith('import '):continue
  k=l.split()[1]
  if k in M['modules'] and k not in seen:
   for t in [k,'Check'+k]:subprocess.run(['sha256sum','-c',t+'.PASS'],cwd=d,check=True,stdout=subprocess.DEVNULL)
   assert h(d/(k+'.lean'))==M['modules'][k]['sourceSHA']
 seen.add(m)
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
gate(){ awk '/MemAvailable/{if($2<7500000)exit 1}' /proc/meminfo;test "$(df -Pk . | awk 'NR==2 {print $4}')" -ge 1677722; }
cd "$D"
export LEAN_PATH="$D:$U:$P0:$Q:$W:$F:$C:$B/old/parent:$B/old/math-full:$LEAN_PATH"
for m in "$@";do
 gate;t=Check$m
 timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.strict.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1 || { cat "$m.strict.log";exit 1; }
 cat "$m.strict.log";audit "$m.lean" "$m.strict.log"
 gate
 timeout "$(remaining)s" python "$ROOT65/time65.py" "$m.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$m" > "$m.K.log" 2>&1 || { tail -20 "$m.K.log";exit 1; }
 grep -Fx "replaying $m" "$m.K.log";sha256sum "$m".{lean,olean,strict.log,strict.stats,K.log,K.stats} > "$m.PASS"
 gate
 timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.stats" "$ROOT65/runtime/bin/lean" --load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -o "$t.olean" "$t.lean" > "$t.log" 2>&1 || { cat "$t.log";exit 1; }
 cat "$t.log";audit "$t.lean" "$t.log"
 gate
 timeout "$(remaining)s" python "$ROOT65/time65.py" "$t.K.stats" "$ROOT65/runtime/bin/leanchecker" -v "$t" > "$t.K.log" 2>&1 || { tail -20 "$t.K.log";exit 1; }
 grep -Fx "replaying $t" "$t.K.log";sha256sum "$t".{lean,olean,stats,log,K.log,K.stats} > "$t.PASS"
 echo "ACTUAL split radial helper strict/K/type/typeK PASS $m"
done
) 9> "$W/../h3-dot-lean.lock"
