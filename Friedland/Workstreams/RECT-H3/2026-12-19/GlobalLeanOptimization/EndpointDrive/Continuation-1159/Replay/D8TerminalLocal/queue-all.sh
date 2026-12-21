#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}; S=$(dirname "$(realpath "$0")")
ns=(D8TerminalLocalWords0 D8TerminalLocalCheck0 D8TerminalLocalArm0)
for i in {1..10}; do
  ns+=("D8TerminalLocalCheck$i")
  ns+=("D8TerminalLocalWords$i" "D8TerminalLocalArm$i")
done
bash "$S/replay.sh" "$B" "$S" /tmp/h3-d8-terminal-1116 "${ns[@]}" D8TerminalLocalAllArms
