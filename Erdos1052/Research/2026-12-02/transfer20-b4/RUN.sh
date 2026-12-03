#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp search.py verify_mode0.py verify_mode1.py parity_audit.py "$work/"
for mode in 0 1; do
  (cd "$work" && python search.py "$mode" 100000000 100000000) > "$work/run$mode.json"
  cmp "run$mode.json" "$work/run$mode.json"
done
(cd "$work" && python -c 'import verify_mode0;verify_mode0.run(100000000,100000000)') > "$work/independent0.json"
cmp independent0.json "$work/independent0.json"
(cd "$work" && python verify_mode1.py 100000000 100000000) > "$work/independent1.json"
cmp independent1.json "$work/independent1.json"
(cd "$work" && python parity_audit.py) > "$work/parity.json"
cmp parity.json "$work/parity.json"
echo ALL_X20_B4_AND_R2_PARITY_CERTIFICATES_REPRODUCED
