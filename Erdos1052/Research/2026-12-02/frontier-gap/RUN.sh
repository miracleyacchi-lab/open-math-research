#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py
python verify.py
python cutoff_certificate.py > cutoff_certificate.json
printf '%s\n' ALL_FRONTIER_GAP_REGRESSIONS_PASSED
