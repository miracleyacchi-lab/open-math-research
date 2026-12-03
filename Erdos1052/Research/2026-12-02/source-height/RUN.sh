#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python audit.py > verification.reproduced.json
cmp verification.json verification.reproduced.json
python verify_envelope.py > independent.reproduced.json
cmp independent_verification.json independent.reproduced.json
rm verification.reproduced.json independent.reproduced.json
printf '%s\n' ALL_SOURCE_HEIGHT_CERTIFICATES_REPRODUCED
