#!/bin/bash
set -euo pipefail
w=/tmp/h3-write193
src="$w/overlap-packed196"
cd "$w/exceptional-third/A17B71C128"
# The probed block must pass on the packed bytes before queuing all
# other arithmetic blocks. Never replace a failed block by a claim.
m=OverlapChart1c605007b091275d9afff309
until [[ -f "$m"Block0.log && ! "$m"Block0.lean -nt "$m"Block0.log ]] && grep -q '^strict exit ' "$m"Block0.log; do sleep 4; done
if ! grep -q '^strict exit 0 ' "$m"Block0.log; then
  exit 1
fi
charts=$(python3 - <<'PY'
import json
D=json.load(open('/tmp/h3-write193/overlap-packed196.json'))
p=next(q for q in D if q['format'][:3]==[17,71,128] and q['receiver']==1 and q['seat']==37)
print(*p['checked_chart_modules'])
PY
)
for m in $(printf '%s\n' $charts | awk '!seen[$0]++'); do
  blocks=()
  for f in "$src/$m"'Block'*.lean; do
    n=$(basename "$f" .lean)
    blocks+=("$n")
    cmp -s "$f" "$n.lean" || cp "$f" .
  done
  for n in "$m" "${m}Data"; do
    cmp -s "$src/$n.lean" "$n.lean" || cp "$src/$n.lean" .
  done
  bash compile_here.sh "${m}Data" "${blocks[@]}" "$m"
done
bash "$w/run_overlap_literals198.sh"
