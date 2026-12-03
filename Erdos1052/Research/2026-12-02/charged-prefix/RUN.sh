#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
python audit.py > /tmp/charged-prefix-audit-replay.json
cmp verification.json /tmp/charged-prefix-audit-replay.json
python multiray.py > /tmp/charged-prefix-ray-replay.json
cmp multiray.json /tmp/charged-prefix-ray-replay.json
echo ALL_CHARGED_PREFIX_CERTIFICATES_REPRODUCED
