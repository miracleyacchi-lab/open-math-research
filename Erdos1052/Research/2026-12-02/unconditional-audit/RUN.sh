#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python audit.py > verification.regen.json
cmp verification.json verification.regen.json
rm verification.regen.json
sha256sum -c SHA256SUMS
printf 'RELAXED_DIAGNOSTICS_REPRODUCED_NOT_H2\n'
