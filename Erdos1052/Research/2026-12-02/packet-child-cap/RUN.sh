#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python audit.py > verification.regenerated.json
cmp verification.json verification.regenerated.json
python verify.py > independent_verification.regenerated.json
cmp independent_verification.json independent_verification.regenerated.json
rm verification.regenerated.json independent_verification.regenerated.json
printf '%s\n' 'Both exact audits reproduced.'
