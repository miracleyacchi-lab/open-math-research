#!/usr/bin/env bash
set -euo pipefail
B=${1:?Lean workspace}
S=$(dirname "$(realpath "$0")")
cd "$S"
for i in $(seq 1 120); do
  [[ -s log/BandArmNWords1522.accepted ]] && break
  sleep 2
done
[[ -s log/BandArmNWords1522.accepted ]]
for n in BandArmMark0Rows0to61522 BandArmMark0Rows6to121522 BandArmMark0Rows12to181522 BandArmMark0Rows18to241522 BandArmNormData01522 BandArmNorm0T01522 BandArmNorm0T61522 BandArmNorm0T121522 BandArmNorm0T181522 BandArmNormMerge01522 BandArmNormPremises01522 BandPhysicalArm951522; do
  bash replay.sh "$B" "$n" || exit $?
done
