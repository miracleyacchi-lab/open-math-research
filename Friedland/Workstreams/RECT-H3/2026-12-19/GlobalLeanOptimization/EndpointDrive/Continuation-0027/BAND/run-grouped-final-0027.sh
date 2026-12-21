#!/usr/bin/env bash
set -euo pipefail
B=$1; D=$(dirname "$(realpath "$0")")
cd "$D"
sha256sum -c --quiet log/BandGroupedPrefix0027.accepted
for start in 106 108 110 112 114 116 118; do
  sha256sum -c --quiet "log/BandRows""$start""To""$((start+2))""1703.accepted"
done
# Previous 104–105 objects are immutable and resolve through the fixed P33 BAND path.
bash replay.sh "$B" BandGroupLower104To1201828 BandLowerGridComplete0027
