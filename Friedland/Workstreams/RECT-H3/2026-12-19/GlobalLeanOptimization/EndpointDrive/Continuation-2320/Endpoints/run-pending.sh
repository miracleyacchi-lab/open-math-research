#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
for attempt in $(seq 1 220); do
  [[ -s log/PencilOddOneSlice2320.accepted ]] && break
  sleep 1
done
sha256sum -c --quiet log/PencilOddOneSlice2320.accepted
bash replay.sh PencilOddGate2320
sha256sum -c --quiet log/PencilOddGate2320.accepted
bash replay.sh OfficialOddPencil2320
