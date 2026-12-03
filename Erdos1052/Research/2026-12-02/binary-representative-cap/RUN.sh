#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.replay.json
cmp verification.json verification.replay.json
python verify.py > independent.replay.json
cmp independent.json independent.replay.json
rm verification.replay.json independent.replay.json
printf 'ALL_BINARY_REPRESENTATIVE_CAP_CONTROLS_REPRODUCED\n'
