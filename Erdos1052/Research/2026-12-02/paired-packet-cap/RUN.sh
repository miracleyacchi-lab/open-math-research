#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python audit.py > verification.second.json
cmp verification.json verification.second.json
python verify.py > independent.second.json
cmp independent.json independent.second.json
rm -f verification.second.json independent.second.json
printf '%s\n' ALL_PAIRED_PACKET_CAP_CERTIFICATES_REPRODUCED
