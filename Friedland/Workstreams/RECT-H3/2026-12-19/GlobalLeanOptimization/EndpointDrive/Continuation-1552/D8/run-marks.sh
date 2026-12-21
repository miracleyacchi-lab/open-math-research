#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; shift
cd "$(dirname "$(realpath "$0")")"
for n in D8ArmH1552 D8ArmFiberX1552 D8ArmFiberY1552 D8ArmPhysical1552; do bash replay.sh "$B" "$n"; done
for m in "$@"; do
  python3 armgen.py "$m"
  for n in "D8ArmData${m}1552" "D8Arm${m}Rows0to71552" "D8Arm${m}Rows7to141552" "D8Arm${m}Rows14to211552" "D8Arm${m}Rows21to281552" "D8Arm${m}Rows28to351552" "D8Arm${m}Rows35to421552" "D8Arm${m}Rows42to491552" "D8ArmAll${m}1552" "D8ArmDone${m}1552"; do
    bash replay.sh "$B" "$n"
  done
done
