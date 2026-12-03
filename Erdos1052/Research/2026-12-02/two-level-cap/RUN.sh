#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.reproduced.json
cmp verification.json verification.reproduced.json
rm verification.reproduced.json
printf '%s\n' TWO_LEVEL_CAP_CERTIFICATES_REPRODUCED
