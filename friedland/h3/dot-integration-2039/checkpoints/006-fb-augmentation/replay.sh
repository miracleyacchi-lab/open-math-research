#!/bin/bash
set -euo pipefail
# replay.sh <restored runtime65 v> <new output dir>
src=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd); work="$2"
(cd "$src"; sha256sum -c SHA256SUMS)
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/FBIntegerAugmentation{,Type}.lean "$work/"
cd "$base"; source env65.sh
export LEAN_PATH="$work:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
lean "${opts[@]}" -o FBIntegerAugmentation.olean FBIntegerAugmentation.lean > strict.log 2>&1
leanchecker -v FBIntegerAugmentation > independent.kernel 2>&1
lean "${opts[@]}" FBIntegerAugmentationType.lean > type.log 2>&1
grep -Fx "replaying FBIntegerAugmentation" independent.kernel
if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' strict.log independent.kernel type.log; then exit 1; fi
