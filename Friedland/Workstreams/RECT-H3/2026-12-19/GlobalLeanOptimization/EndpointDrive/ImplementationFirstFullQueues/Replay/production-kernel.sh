#!/usr/bin/env bash
# Exact research guard; no upload/submission and no native_decide.
set -euo pipefail
root=$PWD
stage=$root/h3-implementation-first/g29
base=$root/h3-recovery-dec19
repo=$root/h3-recovered-dec19
prior=/tmp/h3-conn
kind=${1:-numeric}
[[ "$kind" == numeric || "$kind" == semantic ]]
mkdir -p "$stage"/{obj,log}
export PATH="$base/tools/lean-4.33.1-linux/bin:$PATH"
cd "$repo"
if [[ "$kind" == numeric ]];then
 python - "$stage/BATCH-MANIFEST.jsonl" <<'PY' > "$stage/NUMERIC-QUEUE.txt"
import sys,json
for l in open(sys.argv[1]):
 x=json.loads(l)
 if x['status']!='K-arithmetic':print(x['module'])
PY
 list="$stage/NUMERIC-QUEUE.txt"
else
 list="$stage/SEMANTIC-QUEUE.txt"
fi
lake env bash -c '
 set -euo pipefail
 d=$1; prior=$2; r=$3; queue=$4
 export LEAN_PATH="$d/obj:$prior/obj:/tmp/h3-third-next/obj:/tmp/h3-wide-bestevidence:/tmp/h3-mid-evidence/obj:/tmp/h3-next/obj:$r/obj:$LEAN_PATH"
 while IFS= read -r m; do
   [[ "$m" =~ ^[A-Za-z0-9_]+$ ]] || exit 2
   src="$d/src/$m.lean"; [[ -f "$src" ]]
   sha=$(sha256sum "$src" | cut -d" " -f1)
   # Old receipts are usable only with the same source. No repeat passes.
   if [[ -f "$prior/src/$m.lean" ]] && cmp -s "$src" "$prior/src/$m.lean" &&
      grep -q "exit=0" "$prior/logs/$m.strict" 2>/dev/null &&
      grep -q "exit=0" "$prior/logs/$m.kernel" 2>/dev/null && [[ -f "$prior/obj/$m.olean" ]]; then continue; fi
   if [[ -f "$d/log/$m.accepted" ]] && [[ "$(cat "$d/log/$m.accepted")" == "$sha" ]] &&
      [[ -f "$d/obj/$m.olean" ]]; then continue; fi
   # Distinct long workers remain serial on the existing shared Lean lock.
   while ! (
     flock -w 360 9 || exit 51
     awk "/^MemAvailable:/ {exit \$2<4450000?51:0}" /proc/meminfo || exit 51
     python "$r/run_timed233.py" "$d/log/$m.strict" timeout 130 lean -j1 -M3350 -DwarningAsError=true -R "$d/src" -o "$d/obj/$m.olean" "$src" >"$d/log/$m.log" 2>&1
     code=$?
     if [[ $code != 0 ]]; then rm -f "$d/obj/$m.olean"; exit "$code"; fi
     ! grep -Eq "sorryAx|Lean.ofReduceBool" "$d/log/$m.log" || exit 1
     python "$r/run_timed233.py" "$d/log/$m.kernel" timeout 130 leanchecker -v "$m" >"$d/log/$m.kernel.log" 2>&1 || exit $?
     grep -q "exit=0" "$d/log/$m.strict"; grep -q "exit=0" "$d/log/$m.kernel"
     printf "%s\n" "$sha" > "$d/log/$m.accepted"
   ) 9>"$r/lean.lock"; do
     # Exit on a genuine compile or kernel failure; keep pending jobs resumable.
     if [[ -f "$d/log/$m.strict" ]] && grep -Eq "exit=[1-9]" "$d/log/$m.strict"; then
       printf "strict failed: %s\n" "$m"; exit 1
     fi
     if [[ -f "$d/log/$m.kernel" ]] && grep -Eq "exit=[1-9]" "$d/log/$m.kernel"; then
       printf "independent failed: %s\n" "$m"; exit 1
     fi
     sleep 12
   done
   printf "%s strict+independent PASS\n" "$m"
 done < "$queue"
' _ "$stage" "$prior" "$base" "$list"
