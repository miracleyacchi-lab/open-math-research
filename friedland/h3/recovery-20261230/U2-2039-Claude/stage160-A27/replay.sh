#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:$(pwd)/../stage222-230/lean:$(pwd)/../stage160-A28/lean:$(pwd)/../stage213-221/lean:$(pwd)/../stage160-A29/lean:$(pwd)/../stage202-212/lean:$(pwd)/../stage160-A30/lean:$(pwd)/../stage160-A31/lean:$(pwd)/../stage196-201/lean:$(pwd)/../stage192-195/lean:$(pwd)/../stage160-A32/lean:$(pwd)/../stage181-191/lean:$(pwd)/../stage160-A33/lean:$(pwd)/../stage171-180/lean:$(pwd)/../stage160-A34/lean:$(pwd)/../stage160-A35/lean:$(pwd)/../stage161-169/lean:$(pwd)/../stage160-A36/lean:$(pwd)/../stage155-159/lean:$(pwd)/../stage151-154/lean:$(pwd)/../stage147-150/lean:$(pwd)/../stage125-131-137-142/lean:$(pwd)/../stage123-124-132-136/lean:$(pwd)/../stage120-122-126-130/lean:$(pwd)/../stage113-119/lean:$(pwd)/../stage102-112/lean:$(pwd)/../stage97-101/lean:$(pwd)/../stage94-96/lean:$(pwd)/../stage88-93/lean:$(pwd)/../stage81-87/lean:$(pwd)/../stage77-80/lean:$(pwd)/../stage74-76/lean:$(pwd)/../stage72-73/lean:$(pwd)/../stage68-71/lean:$(pwd)/../stage62-67/lean:$(pwd)/../stage57-61/lean:$(pwd)/../stage55-56/lean:$(pwd)/../stage52-54/lean:$(pwd)/../stage49-51/lean:$(pwd)/../stage40-48/lean:$(pwd)/../stage33-39/lean:$(pwd)/../stage32/lean:$(pwd)/../stage31/lean:$(pwd)/../stage26-30/lean:$(pwd)/../stage23-25/lean:$(pwd)/../stage20-22/lean:$(pwd)/../stage19/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(U2Num27 U2Bin27x27x569 U2Bin27x27x559 U2Bin27x28x593 U2Bin27x28x583 U2Bin27x28x573 U2Bin27x29x606 U2Bin27x29x596 U2Bin27x30x652 U2Bin27x30x641 U2Bin27x30x630 U2Bin27x31x665 U2Bin27x32x689 U2Bin27x33x713 U2Bin27x34x737 U2Bin27x35x761 U2Bin27x36x786 U2Bin27x36x774 U2Bin27x37x810 U2Bin27x37x798 U2Bin27x38x822 U2Bin27x39x859 U2Bin27x39x846 U2Bin27x40x883 U2Bin27x41x908 U2Bin27x42x932 U2Bin27x43x957 U2Row27 U2StageA27)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
