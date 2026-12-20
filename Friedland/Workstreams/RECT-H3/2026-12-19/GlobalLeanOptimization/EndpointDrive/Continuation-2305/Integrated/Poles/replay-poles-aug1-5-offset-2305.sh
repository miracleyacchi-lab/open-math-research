#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-fivecore-poles
for i in ${@:2}; do
  read -ra ms <<< "$(sed -n "${i}p" "$W/logs/POLES-AUG1-5-OFFSET-2305.orders")"
  # Offset imports the same pinned radial data as the rank queue.
  lake env bash "$W/verify.sh" "$B" "PolesPackedAug${i}Data" "${ms[@]}"
  if [[ -s "$W/logs/PolesPackedAug${i}RankSplit.accepted" ]];then
    lake env bash "$W/verify.sh" "$B" "PolesReserveActualAug${i}"
  fi
done
