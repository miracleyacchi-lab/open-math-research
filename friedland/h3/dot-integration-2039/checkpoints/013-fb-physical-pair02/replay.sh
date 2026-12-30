#!/bin/bash
set -euo pipefail
# replay.sh <restored runtime65 v> <verified FB radix witness02 directory> <new work dir>
src=$(cd "$(dirname "$0")" && pwd); base=$(cd "$1" && pwd); deps=$(cd "$2" && pwd); work="$3"
(cd "$src"; sha256sum -c SHA256SUMS)
(cd "$deps"; sha256sum -c "$src/DEPENDENCIES.sha256")
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/FBPhysicalPair02{,Type}.lean "$work/"
cd "$base"; source env65.sh
export LEAN_PATH="$work:$deps:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -DmaxHeartbeats=6000000)
lean "${opts[@]}" -o FBPhysicalPair02.olean FBPhysicalPair02.lean > strict.log 2>&1
leanchecker -v FBPhysicalPair02 > independent.kernel 2>&1
lean "${opts[@]}" FBPhysicalPair02Type.lean > type.log 2>&1
grep -Fx "replaying FBPhysicalPair02" independent.kernel
if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' strict.log independent.kernel type.log; then exit 1; fi
