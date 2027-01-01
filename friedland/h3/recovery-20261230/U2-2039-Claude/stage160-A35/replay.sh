#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:$(pwd)/../stage161-169/lean:$(pwd)/../stage160-A36/lean:$(pwd)/../stage155-159/lean:$(pwd)/../stage151-154/lean:$(pwd)/../stage147-150/lean:$(pwd)/../stage125-131-137-142/lean:$(pwd)/../stage123-124-132-136/lean:$(pwd)/../stage120-122-126-130/lean:$(pwd)/../stage113-119/lean:$(pwd)/../stage102-112/lean:$(pwd)/../stage97-101/lean:$(pwd)/../stage94-96/lean:$(pwd)/../stage88-93/lean:$(pwd)/../stage81-87/lean:$(pwd)/../stage77-80/lean:$(pwd)/../stage74-76/lean:$(pwd)/../stage72-73/lean:$(pwd)/../stage68-71/lean:$(pwd)/../stage62-67/lean:$(pwd)/../stage57-61/lean:$(pwd)/../stage55-56/lean:$(pwd)/../stage52-54/lean:$(pwd)/../stage49-51/lean:$(pwd)/../stage40-48/lean:$(pwd)/../stage33-39/lean:$(pwd)/../stage32/lean:$(pwd)/../stage31/lean:$(pwd)/../stage26-30/lean:$(pwd)/../stage23-25/lean:$(pwd)/../stage20-22/lean:$(pwd)/../stage19/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(U2Bin35x38x1109 U2Bin35x38x1094 U2Bin35x39x1126 U2Bin35x40x1158 U2Bin35x46x1350 U2Bin35x48x1414 U2Bin35x49x1446 U2Row35 U2StageA35)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
