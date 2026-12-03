#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > repeat.json
cmp result.json repeat.json
python verify.py repeat.json > verify_repeat.json
cmp verification.json verify_repeat.json
printf '%s\n' ALL_GROUP_NO_CARRY_CERTIFICATES_REPRODUCED
