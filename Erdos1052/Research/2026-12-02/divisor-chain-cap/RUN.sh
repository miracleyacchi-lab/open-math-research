#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > replay.json
cmp verification.json replay.json
rm replay.json
printf '%s\n' ALL_DIVISOR_CHAIN_CAP_CERTIFICATES_REPRODUCED
