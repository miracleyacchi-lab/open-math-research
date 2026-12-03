#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
python audit.py > "$tmp/verification.json"
cmp verification.json "$tmp/verification.json"
python verify.py > "$tmp/independent.json"
cmp independent.json "$tmp/independent.json"
python small_budget.py > "$tmp/small_budget.json"
cmp small_budget.json "$tmp/small_budget.json"
python packet_path_cap.py 3 > "$tmp/packet_path_cap.json"
cmp packet_path_cap.json "$tmp/packet_path_cap.json"
python verify_packet_path.py > "$tmp/packet_path_independent.json"
cmp packet_path_independent.json "$tmp/packet_path_independent.json"
sha256sum -c SHA256SUMS
echo ALL_HALF_AND_SELECTED_PACKET_CAP_CERTIFICATES_REPRODUCED
