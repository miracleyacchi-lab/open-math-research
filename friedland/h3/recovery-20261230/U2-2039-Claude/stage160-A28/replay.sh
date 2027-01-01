#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:$(pwd)/../stage213-221/lean:$(pwd)/../stage160-A29/lean:$(pwd)/../stage202-212/lean:$(pwd)/../stage160-A30/lean:$(pwd)/../stage160-A31/lean:$(pwd)/../stage196-201/lean:$(pwd)/../stage192-195/lean:$(pwd)/../stage160-A32/lean:$(pwd)/../stage181-191/lean:$(pwd)/../stage160-A33/lean:$(pwd)/../stage171-180/lean:$(pwd)/../stage160-A34/lean:$(pwd)/../stage160-A35/lean:$(pwd)/../stage161-169/lean:$(pwd)/../stage160-A36/lean:$(pwd)/../stage155-159/lean:$(pwd)/../stage151-154/lean:$(pwd)/../stage147-150/lean:$(pwd)/../stage125-131-137-142/lean:$(pwd)/../stage123-124-132-136/lean:$(pwd)/../stage120-122-126-130/lean:$(pwd)/../stage113-119/lean:$(pwd)/../stage102-112/lean:$(pwd)/../stage97-101/lean:$(pwd)/../stage94-96/lean:$(pwd)/../stage88-93/lean:$(pwd)/../stage81-87/lean:$(pwd)/../stage77-80/lean:$(pwd)/../stage74-76/lean:$(pwd)/../stage72-73/lean:$(pwd)/../stage68-71/lean:$(pwd)/../stage62-67/lean:$(pwd)/../stage57-61/lean:$(pwd)/../stage55-56/lean:$(pwd)/../stage52-54/lean:$(pwd)/../stage49-51/lean:$(pwd)/../stage40-48/lean:$(pwd)/../stage33-39/lean:$(pwd)/../stage32/lean:$(pwd)/../stage31/lean:$(pwd)/../stage26-30/lean:$(pwd)/../stage23-25/lean:$(pwd)/../stage20-22/lean:$(pwd)/../stage19/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(U2Num28 U2Bin28x28x607 U2Bin28x28x597 U2Bin28x29x653 U2Bin28x29x642 U2Bin28x29x632 U2Bin28x30x667 U2Bin28x31x692 U2Bin28x32x717 U2Bin28x33x742 U2Bin28x33x731 U2Bin28x34x767 U2Bin28x35x793 U2Bin28x35x780 U2Bin28x36x818 U2Bin28x36x806 U2Bin28x37x831 U2Bin28x38x868 U2Bin28x38x856 U2Bin28x39x894 U2Bin28x40x919 U2Bin28x41x945 U2Bin28x42x970 U2Bin28x43x996 U2Bin28x44x1021 U2Bin28x45x1033 U2Row28 U2StageA28)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
