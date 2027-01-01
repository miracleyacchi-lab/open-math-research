#!/usr/bin/env bash
set -euo pipefail
ulimit -s 262144
cd "$(dirname "$0")"
export LEAN_PATH="$(pwd)/lean:$(pwd)/../stage240-242/lean:$(pwd)/../stage231-239/lean:$(pwd)/../stage160-A27/lean:$(pwd)/../stage222-230/lean:$(pwd)/../stage160-A28/lean:$(pwd)/../stage213-221/lean:$(pwd)/../stage160-A29/lean:$(pwd)/../stage202-212/lean:$(pwd)/../stage160-A30/lean:$(pwd)/../stage160-A31/lean:$(pwd)/../stage196-201/lean:$(pwd)/../stage192-195/lean:$(pwd)/../stage160-A32/lean:$(pwd)/../stage181-191/lean:$(pwd)/../stage160-A33/lean:$(pwd)/../stage171-180/lean:$(pwd)/../stage160-A34/lean:$(pwd)/../stage160-A35/lean:$(pwd)/../stage161-169/lean:$(pwd)/../stage160-A36/lean:$(pwd)/../stage155-159/lean:$(pwd)/../stage151-154/lean:$(pwd)/../stage147-150/lean:$(pwd)/../stage125-131-137-142/lean:$(pwd)/../stage123-124-132-136/lean:$(pwd)/../stage120-122-126-130/lean:$(pwd)/../stage113-119/lean:$(pwd)/../stage102-112/lean:$(pwd)/../stage97-101/lean:$(pwd)/../stage94-96/lean:$(pwd)/../stage88-93/lean:$(pwd)/../stage81-87/lean:$(pwd)/../stage77-80/lean:$(pwd)/../stage74-76/lean:$(pwd)/../stage72-73/lean:$(pwd)/../stage68-71/lean:$(pwd)/../stage62-67/lean:$(pwd)/../stage57-61/lean:$(pwd)/../stage55-56/lean:$(pwd)/../stage52-54/lean:$(pwd)/../stage49-51/lean:$(pwd)/../stage40-48/lean:$(pwd)/../stage33-39/lean:$(pwd)/../stage32/lean:$(pwd)/../stage31/lean:$(pwd)/../stage26-30/lean:$(pwd)/../stage23-25/lean:$(pwd)/../stage20-22/lean:$(pwd)/../stage19/lean:${LEAN_PATH:?Point LEAN_PATH at the small environment with the Claude stage 3/5 transfers and Mathlib.}"
lean --version | grep -F '4.33.1'
mkdir -p replay
cd lean
modules=(U2Num26 U2Bin26x26x522 U2Bin26x27x545 U2Bin26x27x535 U2Bin26x28x568 U2Bin26x28x558 U2Bin26x29x591 U2Bin26x29x581 U2Bin26x30x604 U2Bin26x30x594 U2Bin26x31x648 U2Bin26x31x637 U2Bin26x31x627 U2Bin26x32x660 U2Bin26x33x684 U2Bin26x34x707 U2Bin26x35x730 U2Bin26x35x719 U2Bin26x36x753 U2Bin26x37x777 U2Bin26x37x765 U2Bin26x38x800 U2Bin26x38x788 U2Bin26x39x812 U2Bin26x40x847 U2Bin26x40x835 U2Bin26x41x871 U2Bin26x41x858 U2Bin26x41x846 U2Bin26x42x894 U2Row26 U2StageA26)
for name in "${modules[@]}"; do
  lean -j1 -DwarningAsError=true -Ddebug.skipKernelTC=false -Dexponentiation.threshold=32000000 -o "$name.olean" "$name.lean" >"../replay/$name.log" 2>&1
  leanchecker -v "$name" >"../replay/$name.check" 2>&1
  grep -F "replaying $name" "../replay/$name.check"
  if grep -E 'error:|warning:|sorryAx|Lean.ofReduce|trustCompiler' "../replay/$name.log" "../replay/$name.check"; then exit 1; fi
done
