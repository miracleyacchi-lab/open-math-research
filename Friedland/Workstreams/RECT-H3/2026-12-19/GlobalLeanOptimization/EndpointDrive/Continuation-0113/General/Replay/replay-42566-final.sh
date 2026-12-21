#!/usr/bin/env bash
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd)
for j in {0..56}; do
  test -s "$D/GF5ShardF42566C$j.accepted" || { printf 'C%s missing; resume numeric queue first\n' "$j" >&2; exit 75; }
done
bash "$D/replay-group.sh" GF5ShardF42566CfgA0113 GF5ShardF42566CfgB0113 GF5ShardF42566CfgC0113 GF5ShardF42566Config
for j in {0..6}; do
  while IFS= read -r -d '' f; do
    bash "$D/replay-group.sh" "$(basename "$f" .lean)"
  done < <(find "$D" -maxdepth 1 -name "GF5ShardF42566Math${j}Part*v0005.lean" -print0 | sort -zV)
  bash "$D/replay-group.sh" GF5ShardF42566Math$j
done
for m in GF5ShardF42566Math7 GF5ShardF42566VQREarly0113 GF5ShardF42566VQR GF5ShardF42566VG GF5ShardF42566VHG GF5ShardF42566VHS GF5ShardF42566VOwn GF5ShardF42566Grid P35D2Exact0113 OfficialD2FourthAxis425660113; do
  bash "$D/replay-group.sh" "$m"
done
