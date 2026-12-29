#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
envbase=$(cd "${1:?fixed Lean 65 environment}" && pwd)
cache=$(cd "${2:?expanded H3_U4_Objects950 directory}" && pwd)
prev=$(cd "${3:?expanded H3_U4_Recovery951 directory}" && pwd)
fc=$(cd "${4:?expanded H3_FC_Root979 directory}" && pwd)
work=${5:?new working directory}
scope=$(cd "${6:?expanded H3_Reduction993}" && pwd)
(cd "$here";sha256sum -c --quiet SHA256SUMS)
(cd "$scope";sha256sum -c --quiet SHA256SUMS;python3 validate.py)
(cd "$cache";sha256sum -c --quiet "$prev/objects.sha256")
(cd "$fc";sha256sum -c --quiet SHA256SUMS)
mkdir "$work"
work=$(cd "$work" && pwd)
cd "$envbase";source ./env65.sh
cd "$work"
tar --zstd -xf "$fc/objects979.tar.zst"
sha256sum -c --quiet "$fc/objects979.sha256"
cp "$prev"/oldlink/{Remainder269,Root951}.olean .
cp "$here"/u2/*.lean .
export LEAN_PATH="$work:$scope/bin:$cache/objects:$LEAN_PATH"
ulimit -s 262144
for m in Rim994 Limits995 Direct996;do
  lean --load-dynlib="$envbase/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$m.olean" "$m.lean" > "$m.log" 2>&1 || { head -18 "$m.log"; exit 1; }
  leanchecker -v "$m" > "$m.kernel" 2>&1
  grep -Fx "replaying $m" "$m.kernel"
  if grep -Eq 'error:|sorryAx|warning:|Lean.ofReduce|trustCompiler' "$m.log" "$m.kernel";then exit 2;fi
done
python3 "$here/u2/check-boundary.py" > boundary.log
cmp "$here/u2/boundary.log" boundary.log
