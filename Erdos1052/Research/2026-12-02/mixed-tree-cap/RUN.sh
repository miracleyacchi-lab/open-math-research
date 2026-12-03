#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py
python verify.py
python halves.py
python verify_halves.py > halves_independent.json
python quotients.py
python verify_quotients.py > quotients_independent.json
printf '%s\n' ALL_MIXED_TREE_CAP_CERTIFICATES_REPRODUCED
