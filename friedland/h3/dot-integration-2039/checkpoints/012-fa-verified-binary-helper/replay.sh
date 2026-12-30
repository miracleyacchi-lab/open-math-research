#!/bin/bash
set -euo pipefail
# replay.sh <restored base dir> <new work dir>
src=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd); work="$2"
(cd "$src"; sha256sum -c SHA256SUMS)
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/{FABinaryFast.lean,CheckFABinaryFast.lean} "$work/"
cd "$base/v"; source env65.sh
export LEAN_PATH="$work:$base/old/parent:$base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
lean "${opts[@]}" -o FABinaryFast.olean FABinaryFast.lean > strict.log 2>&1
leanchecker -v FABinaryFast > independent.kernel 2>&1
lean "${opts[@]}" CheckFABinaryFast.lean > type.log 2>&1
grep -Fx "replaying FABinaryFast" independent.kernel
if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' strict.log independent.kernel type.log; then exit 1; fi
