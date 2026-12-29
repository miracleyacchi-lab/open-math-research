#!/usr/bin/env bash
# Rebuild against an already verified parent and the separate U2 workspace.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
envbase=$(cd "${1:?full environment}" && pwd)
cache=$(cd "${2:?cache 950}" && pwd)
prev=$(cd "${3:?recovery 951}" && pwd)
scope=$(cd "${4:?reduction 993}" && pwd)
archive=$(cd "${5:?archive 992}" && pwd)
parent=$(cd "${6:?replay-parent work}" && pwd)
scratch=$(cd "${7:?replay-u2 work}" && pwd)
work=${8:?new work directory}
mode=${9:-rebuild}
case "$mode" in object|rebuild) ;; *)exit 2;; esac
(cd "$here";sha256sum -c --quiet SHA256SUMS;python3 audit.py)
(cd "$archive";sha256sum -c --quiet SHA256SUMS)
(cd "$parent";sha256sum -c "$here/reference/Joined992.sha256")
python3 "$here/census.py" > /dev/null
mkdir "$work"
work=$(cd "$work" && pwd)
cd "$envbase"
source ./env65.sh
cd "$work"
export MIMALLOC_PURGE_DELAY=0
export LEAN_PATH="$work:$parent:$parent/parent:$parent/math:$cache/objects:$parent/extra:$scratch:$scope/bin:$prev/oldlink:$LEAN_PATH"
ulimit -s 262144
opts=(--load-dynlib="$envbase/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
cp "$here"/logic/*.lean .
if [[ "$mode" == object ]];then
  tar --zstd -xf "$here/objects1011.tar.zst"
  sha256sum --quiet -c "$here/objects.sha256"
fi
recheck(){
  local m=$1
  leanchecker -v "$m" >"$m.kernel" 2>&1 || { tail -20 "$m.kernel";exit 1; }
  grep -Fx "replaying $m" "$m.kernel"
  if grep -Eq 'sorryAx|Lean.ofReduce|Lean.trustCompiler|warning:|error:' "$m.kernel";then exit 2;fi
}
while read -r m;do
  if [[ "$mode" == rebuild ]];then
    lean "${opts[@]}" -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { head -25 "$m.log";exit 1; }
    if grep -Eq 'sorryAx|Lean.ofReduce|Lean.trustCompiler|warning:|error:' "$m.log";then exit 2;fi
  fi
  recheck "$m"
done < "$here/order.txt"
if [[ "$mode" == rebuild ]];then
  lean "${opts[@]}" --run Join1011.lean >join1011.log 2>&1 || { tail -18 join1011.log;exit 1; }
  grep -F 'AXIOMS RectangularH3.Unified269.bundle1011' join1011.log
  grep -F 'Kernel checked both constructions, five examples, d through 57 and the H3 equivalence.' join1011.log
fi
recheck Joined1011
