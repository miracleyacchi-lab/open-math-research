#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
runtime=$(cd "${1:?directory with env65.sh}" && pwd)
base=$(cd "${2:?directory with objects/}" && pwd)
prev=$(cd "${3:?directory with oldlink/ from H3_U4_Recovery951}" && pwd)
mode=${4:-root}
jobs=${JOBS:-2}
case "$mode" in root|rebuild|kernel) ;; *) echo "expected root, kernel, or rebuild";exit 1;; esac
cd "$here"
sha256sum -c --quiet SHA256SUMS
python3 check_records.py
cd "$prev"
sha256sum -c --quiet "$here/base951.sha256"
cd "$base"
sha256sum -c --quiet "$prev/objects.sha256"
cd "$runtime"
sha256sum -c --quiet "$prev/ENVIRONMENT.sha256"
source env65.sh
tempdir=$(mktemp -d)
trap 'rm -rf -- "$tempdir"' EXIT
cd "$tempdir"
ulimit -s 262144
cp "$prev"/oldlink/{Remainder269,Root951}.olean .
cp "$here"/source/*.lean .
export LEAN_PATH="$PWD:$base/objects:$LEAN_PATH"
export runtime mode
if [ "$mode" != rebuild ];then
  tar --zstd -xf "$here/objects979.tar.zst"
  sha256sum -c --quiet "$here/objects979.sha256"
fi
fc_check_module () {
  m="$1"
  if [ "$mode" = rebuild ] || [ "$m" = Root979 ];then
    lean --load-dynlib="$runtime/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 \
      -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { tail -25 "$m.log";return 1; }
    if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool|Lean.ofReduceNat|Lean.trustCompiler' "$m.log";then return 1;fi
    if [ "$m" = Root979 ];then
      cat "$m.log"
      test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$m.log")" = 6 || return 1
    fi
  fi
  leanchecker -v "$m" > "$m.kernel" 2>&1 || { tail -25 "$m.kernel";return 1; }
  grep -Fx "replaying $m" "$m.kernel" || return 1
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduceBool|Lean.ofReduceNat|Lean.trustCompiler' "$m.kernel";then return 1;fi
}
export -f fc_check_module
if [ "$mode" != root ];then
  while read -r m;do fc_check_module "$m";done < "$here/core.txt"
  xargs -r -n1 -P "$jobs" bash -c 'fc_check_module "$1"' _ < "$here/certificates.txt"
  while read -r m;do fc_check_module "$m";done < "$here/join.txt"
else
  fc_check_module Root979
fi
lean --load-dynlib="$runtime/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$here/Audit979.lean" "$prev/old/Root269.olean" Root979.olean
lean --load-dynlib="$runtime/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false --run "$prev/Graph950.lean" Root979 "$prev/old/IndependentLeafPortsForActual199Dec25.olean" > graph979.raw
python3 "$here/auditgraph.py" "$prev" > graph979.check
cmp graph979.check "$here/records/graph979.check"
cat graph979.check
echo "FC verified for mode $mode"
