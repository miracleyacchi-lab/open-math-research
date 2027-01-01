#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:$(pwd)/../stage258-259/lean:$(pwd)/../stage253-257/lean:$(pwd)/../stage243-252/lean:$(pwd)/../stage160-A26/lean:$(pwd)/../stage240-242/lean:$(pwd)/../stage231-239/lean:$(pwd)/../stage160-A27/lean:$(pwd)/../stage222-230/lean:$(pwd)/../stage160-A28/lean:$(pwd)/../stage213-221/lean:$(pwd)/../stage160-A29/lean:$(pwd)/../stage202-212/lean:$(pwd)/../stage160-A30/lean:$(pwd)/../stage160-A31/lean:$(pwd)/../stage196-201/lean:$(pwd)/../stage192-195/lean:$(pwd)/../stage160-A32/lean:$(pwd)/../stage181-191/lean:$(pwd)/../stage160-A33/lean:$(pwd)/../stage171-180/lean:$(pwd)/../stage160-A34/lean:$(pwd)/../stage160-A35/lean:$(pwd)/../stage161-169/lean:$(pwd)/../stage160-A36/lean:$(pwd)/../stage155-159/lean:$(pwd)/../stage151-154/lean:$(pwd)/../stage147-150/lean:$(pwd)/../stage125-131-137-142/lean:$(pwd)/../stage123-124-132-136/lean:$(pwd)/../stage120-122-126-130/lean:$(pwd)/../stage113-119/lean:$(pwd)/../stage102-112/lean:$(pwd)/../stage97-101/lean:$(pwd)/../stage94-96/lean:$(pwd)/../stage88-93/lean:$(pwd)/../stage81-87/lean:$(pwd)/../stage77-80/lean:$(pwd)/../stage74-76/lean:$(pwd)/../stage72-73/lean:$(pwd)/../stage68-71/lean:$(pwd)/../stage62-67/lean:$(pwd)/../stage57-61/lean:$(pwd)/../stage55-56/lean:$(pwd)/../stage52-54/lean:$(pwd)/../stage49-51/lean:$(pwd)/../stage40-48/lean:$(pwd)/../stage33-39/lean:$(pwd)/../stage32/lean:$(pwd)/../stage31/lean:$(pwd)/../stage26-30/lean:$(pwd)/../stage23-25/lean:$(pwd)/../stage20-22/lean:$(pwd)/../stage19/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(U2Num25 U2Bin25x25x478 U2Bin25x26x500 U2Bin25x26x490 U2Bin25x27x522 U2Bin25x28x544 U2Bin25x28x534 U2Bin25x29x566 U2Bin25x29x556 U2Bin25x30x588 U2Bin25x30x577 U2Bin25x30x568 U2Bin25x31x599 U2Bin25x31x589 U2Bin25x32x643 U2Bin25x32x632 U2Bin25x32x621 U2Bin25x33x654 U2Bin25x34x677 U2Bin25x35x699 U2Bin25x36x721 U2Bin25x36x710 U2Bin25x37x744 U2Bin25x38x766 U2Bin25x38x755 U2Bin25x39x789 U2Bin25x39x777 U2Bin25x40x800 U2Bin25x41x834 U2Bin25x41x822 U2Bin25x42x833 U2Row25 U2StageA25)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
