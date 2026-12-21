#!/bin/bash
set -euo pipefail
B=$PWD; D="$B/h3-publish-1445/D8Large"
while read -r m; do
 [[ ! -f "$D/log/$m.accepted" ]] || { (cd "$D"; sha256sum -c --quiet "log/$m.accepted"); continue; }
 bash "$D/replay.sh" "$B" "$m"
done < "$D/SHARD-ORDER"
