#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
envbase=$(cd "${1:?full Lean 65 environment}" && pwd)
cache=$(cd "${2:?expanded H3_U4_Objects950 directory}" && pwd)
prev=$(cd "${3:?expanded H3_U4_Recovery951 directory}" && pwd)
fc=$(cd "${4:?expanded H3_FC_Root979 directory}" && pwd)
work=${5:?new working directory}
scope=$(cd "${6:?expanded H3_Reduction993}" && pwd)
mode=${7:-saved}
export MIMALLOC_PURGE_DELAY=0
(cd "$scope"; sha256sum -c --quiet SHA256SUMS; python3 validate.py)
case "$mode" in saved|rebuild|object) ;; *) exit 2;; esac
(cd "$here";sha256sum -c --quiet SHA256SUMS)
(cd "$cache";sha256sum -c --quiet "$prev/objects.sha256")
(cd "$fc";sha256sum -c --quiet SHA256SUMS)
mkdir "$work"
work=$(cd "$work" && pwd)
python3 "$here/materialize.py" "$envbase" "$cache" "$prev" "$work/parent"
cd "$work"; mkdir math extra
cp -rs "$envbase/math/.lake/build/lib/lean/Mathlib" math
cp -r --remove-destination "$prev/runtime/objects/Mathlib" math
(cd math;sha256sum -c "$prev/runtime/math-extra.sha256")
(cd extra;tar --zstd -xf "$fc/objects979.tar.zst";sha256sum -c --quiet "$fc/objects979.sha256")
if [[ "$mode" == rebuild ]];then
  bash "$scope/replay-scope.sh" "$envbase" "$cache" "$prev" "$fc" "$work/compiled"
  new="$work/compiled"
else
  new="$scope/bin"
fi
cd "$envbase";source ./env65.sh
cd "$work"
ulimit -s 262144
opts=(--load-dynlib="$envbase/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
export LEAN_PATH="$work:$work/parent:$work/math:$cache/objects:$work/extra:$new:$prev/oldlink:$LEAN_PATH"
cp "$here/join/"{Root269,Join992,Imports}.lean ./
lean "${opts[@]}" --run Imports.lean Root269 > imports.tsv
! grep -q '^Missing' imports.tsv || exit 2
test "$(grep -c $'^M\t' imports.tsv)" = 8907
if [[ "$mode" == rebuild ]];then
 lean "${opts[@]}" -o Root269.olean Root269.lean >Root269.log 2>&1
 leanchecker -v Root269 >Root269.kernel 2>&1
 grep -Fx 'replaying Root269' Root269.kernel
else
 cp -L "$work/parent/Root269.olean" .
fi
sha256sum -c "$prev/old/Root269.PASS"
if [[ "$mode" == object ]];then
 zstd -dq "$here/Joined992.olean.zst" -o Joined992.olean
 sha256sum -c "$here/Joined992.sha256"
else
lean "${opts[@]}" --run Join992.lean "$here/join/heads992.txt" "$here/join/extract992.txt" >join992.log 2>&1
grep -F 'Kernel checked old root, U4, FC and three-input equivalence.' join992.log
grep -F 'AXIOMS RectangularH3.Unified269.official992' join992.log
fi
leanchecker -v Joined992 >Joined992.kernel 2>&1
grep -Fx 'replaying Joined992' Joined992.kernel
if grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' Joined992.kernel;then exit 2;fi
