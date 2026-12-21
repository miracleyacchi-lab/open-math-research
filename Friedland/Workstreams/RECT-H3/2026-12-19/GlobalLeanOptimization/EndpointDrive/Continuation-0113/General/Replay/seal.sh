#!/usr/bin/env bash
set -euo pipefail
W=$(cd "$(dirname "$0")" && pwd); B=$(dirname "$W")
D="$B/h3-publish-0113/General"
mkdir -p "$D"/{Verified,Pending,Diagnostics,Replay}
for f in "$W"/*.lean; do
  m=$(basename "$f" .lean)
  [[ ! -f "$B/h3-gf5-42566-data-0113-seal/Verified/$m.accepted" ]] || continue
  if [[ -s "$W/$m.accepted" ]]; then
    (cd "$W"; sha256sum -c --quiet "$m.accepted")
    while read -r _ g; do cp "$W/$g" "$D/Verified/"; done <"$W/$m.accepted"
    cp "$W/$m.accepted" "$D/Verified/"
    rm -f "$D/Pending/$m.lean"
  else
    case "$m" in GF5Shard*DataPart*) continue;; esac
    cp "$f" "$D/Pending/"
  fi
done
cp "$W"/P35D2Exact0113.MissingBandPath.strict.log "$D/Diagnostics/"
for log in "$W"/group*.guard.tsv; do grep -q "^released" "$log" && cp "$log" "$D/Replay/" || :; done
frontier=-1
while [[ -s "$W/GF5ShardF42566C$((frontier+1)).accepted" ]]; do ((frontier+=1)) || :; done
sed "s/FIXME_PROGRESS/ 受理済みの連続区間は C0–C$frontier。/" "$W/STATUS.ja.md" >"$D/STATUS.ja.md"
cp "$W"/{STRICT-LEAN-PATH,K-LEAN-PATH,replay-group.sh,replay-42566-numeric-split.sh,replay-42566-final.sh,split-archived-proof-module.py,F42566-C1.modules,F42566-C38.modules,ORIGINAL-SOURCE-PINS.sha256,make-metrics.py,seal.sh} "$D/Replay/"
(cd "$W"; python3 make-metrics.py) >"$D/Replay/METRICS.tsv"
(cd "$D/Verified"; find . -maxdepth 1 -type f ! -name SHA256SUMS -print0 | sort -z | xargs -0 -r sha256sum >SHA256SUMS; sha256sum -c --quiet SHA256SUMS)
(cd "$D"; find . -type f ! -path ./SHA256SUMS -print0 | sort -z | xargs -0 sha256sum >SHA256SUMS; sha256sum -c --quiet SHA256SUMS)
sha256sum "$D"/{Verified/,}SHA256SUMS
