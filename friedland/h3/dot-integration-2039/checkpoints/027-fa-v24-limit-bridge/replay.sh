#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd); base=$(cd "$1" && pwd); deps=$(cd "$2" && pwd); work="$3"
(cd "$src"; sha256sum -c SHA256SUMS)
(cd "$deps"; sha256sum -c "$src/DEPENDENCIES.sha256")
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/*.lean "$work/"
cd "$base/v"; source env65.sh
export LEAN_PATH="$work:$deps:$base/old/parent:$base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -M3350 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
lean "${opts[@]}" -o FAV24LimitKernel2039.olean FAV24LimitKernel2039.lean > strict.log 2>&1
leanchecker -v FAV24LimitKernel2039 > independent.kernel 2>&1
lean "${opts[@]}" CheckFAV24Limit2039.lean > type.log 2>&1
grep -Fx "replaying FAV24LimitKernel2039" independent.kernel
if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' strict.log independent.kernel type.log; then exit 1; fi
