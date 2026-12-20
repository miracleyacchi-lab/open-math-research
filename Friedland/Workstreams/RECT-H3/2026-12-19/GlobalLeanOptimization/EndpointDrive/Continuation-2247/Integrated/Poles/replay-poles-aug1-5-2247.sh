#!/usr/bin/env bash
# Run from fixed h3-restored-v4. Existing matching receipts are skipped by verify.sh.
set -euo pipefail
B=$1; D=$B/h3-fivecore-poles
while IFS= read -r line; do
  read -ra ms <<< "$line"
  lake env bash "$D/verify.sh" "$B" "${ms[@]}"
done < "$D/logs/POLES-AUG1-5-2247.orders"
