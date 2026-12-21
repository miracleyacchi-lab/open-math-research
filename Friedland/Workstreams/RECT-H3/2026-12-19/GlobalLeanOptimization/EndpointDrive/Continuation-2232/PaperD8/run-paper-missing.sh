#!/usr/bin/env bash
set -euo pipefail
B=${1:?workspace}
S=$(dirname "$(realpath "$0")")
(cd "$B/h3-publish-2123/PaperD8"; sha256sum -c --quiet ACCEPTED-SHA256SUMS)
for n in D8LinkedCoreInv32To402123 D8LinkedCoreInv40To482123 D8LinkedCoreDone2123 \
  D8LinkedAlt52123 D8LinkedAlt62123 D8LinkedAlt72123 D8LinkedAltDone2123 D8LinkedActualWitness2123 \
  D8PoolSelect2232 D8Actual57_2232 D8DirectSubset2232 D8BlockRoster2232 D8Blocks2232; do
  bash "$S/replay.sh" "$B" "$n"
done
bash "$S/replay-plateau.sh" "$B" D8Plateau2232
