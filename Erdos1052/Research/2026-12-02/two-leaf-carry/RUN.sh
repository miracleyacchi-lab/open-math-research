#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.new.json
cmp verification.json verification.new.json
python verify.py > independent.new.json
cmp independent.json independent.new.json
rm verification.new.json independent.new.json
printf '%s\n' ALL_TWO_LEAF_CARRY_CERTIFICATES_REPRODUCED
