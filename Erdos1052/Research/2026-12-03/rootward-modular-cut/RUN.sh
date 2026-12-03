#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 audit.py > /tmp/erdos1052-rootward-primary.json
python3 verify.py > /tmp/erdos1052-rootward-independent.json
cmp verification.json /tmp/erdos1052-rootward-primary.json
cmp independent.json /tmp/erdos1052-rootward-independent.json
echo ALL_ROOTWARD_CUT_CONTROLS_REPRODUCED
