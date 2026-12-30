#!/bin/bash
set -euo pipefail
# replay.sh <restored runtime65 v> <directory with exact four dependency objects> <new work dir>
src=$(cd "$(dirname "$0")" && pwd); base=$(cd "$1" && pwd); deps=$(cd "$2" && pwd); work="$3"
(cd "$src"; sha256sum -c SHA256SUMS)
(cd "$deps"; sha256sum -c "$src/DEPENDENCIES.sha256")
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/*.lean "$work/"
cd "$base"; source env65.sh
export LEAN_PATH="$work:$deps:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
for m in FBRadixRect FBPivotA02 FBPivotB02 FBPair02KernelV2; do
 lean "${opts[@]}" -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1
 leanchecker -v "$m" > "$m.kernel.log" 2>&1
 lean "${opts[@]}" "${m}Type.lean" > "$m.type.log" 2>&1
 grep -Fx "replaying $m" "$m.kernel.log"
 if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "$m.strict.log" "$m.kernel.log" "$m.type.log"; then exit 1; fi
done
