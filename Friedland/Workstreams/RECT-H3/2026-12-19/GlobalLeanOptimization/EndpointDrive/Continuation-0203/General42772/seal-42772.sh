#!/usr/bin/env bash
set -euo pipefail
B=$(cd "$(dirname "$0")/../.." && pwd)
W="$B/h3-d2-0203"
D="$B/h3-publish-0203/General42772"
mkdir -p "$D"/{Verified,Replay}
for r in "$W"/GF5ShardF42772*.accepted; do
  (cd "$W"; sha256sum -c --quiet "$(basename "$r")")
  while read -r _ f; do cp "$W/$f" "$D/Verified/"; done < "$r"
  cp "$r" "$D/Verified/"
done
for r in "$W"/group-GF5ShardF42772*.guard.tsv; do
  grep -q '^released' "$r" && cp "$r" "$D/Replay/" || :
done
cp "$W"/{GF5ShardF42772Data.modules,GF5ShardF42772C1.modules,F42772-SOURCE-PINS.sha256} "$D/Replay/"
(cd "$D"; find . -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 sha256sum > SHA256SUMS; sha256sum -c --quiet SHA256SUMS)
