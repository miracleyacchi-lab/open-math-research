#!/usr/bin/env bash
set -euo pipefail
B=${1:?root}
cd "$(dirname "$(realpath "$0")")"
for lo in 8 16 24 32 40; do
  a=D8LinkedCoreInv${lo}To$((lo+8))2123
  for try in 1 2; do
    if bash replay.sh "$B" "$a"; then break; else rc=$?; fi
    if ((rc != 75 || try==2)); then exit "$rc"; fi
  done
done
bash replay.sh "$B" D8LinkedCoreDone2123
