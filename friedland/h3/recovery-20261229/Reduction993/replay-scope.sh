#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
envbase=$(cd "${1:?Lean 65 with env65.sh}" && pwd)
cache=$(cd "${2:?expanded H3_U4_Objects950 directory}" && pwd)
prev=$(cd "${3:?expanded H3_U4_Recovery951 directory}" && pwd)
fc=$(cd "${4:?expanded H3_FC_Root979 directory}" && pwd)
work=${5:?new working directory}
(cd "$here";sha256sum -c --quiet SHA256SUMS)
(cd "$cache";sha256sum -c --quiet "$prev/objects.sha256")
(cd "$fc";sha256sum -c --quiet SHA256SUMS)
mkdir "$work"
work=$(cd "$work" && pwd)
cd "$envbase"
source ./env65.sh
cd "$work"
tar --zstd -xf "$fc/objects979.tar.zst"
sha256sum -c --quiet "$fc/objects979.sha256"
cp "$prev"/oldlink/{Remainder269,Root951}.olean .
cp "$here"/logic/*.lean .
export LEAN_PATH="$work:$cache/objects:$LEAN_PATH"
ulimit -s 262144
for m in Cert987 Pack987_13 Pack987_25 Pack987_31 Pack987_36 Pack987_40 Pack987_44 All987 Scalar982 Bound989 Ceiling991 Five980 Grid981 Root988 Scope990 Inputs993;do
 lean --load-dynlib="$envbase/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { head -18 "$m.log";exit 2; }
 leanchecker -v "$m" >"$m.kernel" 2>&1
 grep -Fx "replaying $m" "$m.kernel"
 if grep -E 'sorryAx|Lean.ofReduceBool|Lean.ofReduceNat|Lean.trustCompiler|error:|warning:' "$m.log" "$m.kernel"; then exit 2;fi
done
