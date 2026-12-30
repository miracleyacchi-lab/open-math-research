#!/bin/bash
set -euo pipefail
# usage: replay.sh <restored runtime65 v> <verified 2039 objects> <new workdir>
src=$(cd "$(dirname "$0")" && pwd)
base=$(cd "$1" && pwd); obj=$(cd "$2" && pwd); work="$3"
(cd "$src"; sha256sum -c SHA256SUMS)
(cd "$obj"; sha256sum -c "$src/DEPENDENCIES.sha256")
mkdir "$work"; work=$(cd "$work" && pwd)
cp "$src"/{DotFiniteCutGate2039.lean,ImportAudit2039.lean} "$work/"
cd "$base"; source env65.sh
export LEAN_PATH="$work:$obj:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$work"; ulimit -s 262144
opts=(--load-dynlib="$ROOT65/runtime/n.so" -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000)
lean "${opts[@]}" -o DotFiniteCutGate2039.olean DotFiniteCutGate2039.lean > strict.log 2>&1
leanchecker -v DotFiniteCutGate2039 > independent.kernel 2>&1
lean "${opts[@]}" ImportAudit2039.lean > import.log 2>&1
grep -Fx "replaying DotFiniteCutGate2039" independent.kernel
if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' strict.log independent.kernel import.log; then exit 1; fi
