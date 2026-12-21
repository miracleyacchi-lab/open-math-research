#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
bash "$D/replay-group.sh" GF5ShardF42566C0
mapfile -t c1 <"$D/F42566-C1.modules"
for ((j=0; j<${#c1[@]}; j+=4)); do
  bash "$D/replay-group.sh" "${c1[@]:j:4}"
done
for ((first=2; first<=56; first+=4)); do
  a=()
  for ((j=first; j<first+4 && j<=56; j++)); do a+=("GF5ShardF42566C$j"); done
  if (( first == 38 )); then
    while IFS= read -r mod; do bash "$D/replay-group.sh" "$mod"; done < "$D/F42566-C38.modules"
    a=("${a[@]:1}")
  fi
  bash "$D/replay-group.sh" "${a[@]}"
done
