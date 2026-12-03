#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.replay.json
cmp verification.json verification.replay.json
python verify.py > independent.replay.json
cmp independent.json independent.replay.json
rm verification.replay.json independent.replay.json
echo ALL_LEAST_LEAF_CAP_CERTIFICATES_REPRODUCED
