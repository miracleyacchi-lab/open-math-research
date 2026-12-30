#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd); base=$(cd "$1" && pwd); work="$2"
(cd "$src"; sha256sum -c SHA256SUMS)
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/*.lean "$work/"
cd "$base/v"; source env65.sh
export LEAN_PATH="$work:$base/old/parent:$base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
for m in FAV24Divided2039 FAV24CyclicKernel2039; do
 lean "${opts[@]}" -o "$m.olean" "$m.lean" > "$m.strict.log" 2>&1
 leanchecker -v "$m" > "$m.kernel.log" 2>&1
 grep -Fx "replaying $m" "$m.kernel.log"
 if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "$m.strict.log" "$m.kernel.log"; then exit 1; fi
done
lean "${opts[@]}" CheckFAV24Cyclic2039.lean > exact-type.log 2>&1
