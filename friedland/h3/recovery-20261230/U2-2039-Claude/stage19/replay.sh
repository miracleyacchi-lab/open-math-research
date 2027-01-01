#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(GeminiLargeA12Core GeminiF2Core GeminiSmallBCore GeminiRest5Core GeminiThm74Core GeminiThm74AlgCore U2Arithmetic19 U2Prices19 U2Supply19 U2Stage19)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
