#!/usr/bin/env bash
set -euo pipefail
B=$(realpath "${1:?workspace root}"); shift
S=$B/h3-spine-2247
export PATH="$B/h3-recovery-tools/lean-4.33.1-linux/bin:$PATH"
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:$B/h3-band-rehydrate/obj:${LEAN_PATH:-}"
cd "$B/h3-restored-v4"
mods=("$@")
for m in "${mods[@]}"; do
  src="$S/$m.lean"
  args=()
  while read -r dep; do
    for dir in "$S/obj" "$B/h3-shared-spine-arithmetic/obj" "$B/h3-band-rehydrate/obj"; do
      if [[ -s "$dir/$dep.olean" ]]; then args+=(--input "$dir/$dep.olean"); break; fi
    done
  done < <(awk '/^import /{print $2}' "$src")
  while read -r decl; do args+=(--decl "$decl"); done < <(python3 - "$src" <<'PY'
import re,sys
ns=[]
for line in open(sys.argv[1]):
    if m:=re.match(r'^namespace (\S+)',line): ns.append(m[1])
    if m:=re.match(r'^end (\S+)',line):
        if ns and ns[-1]==m[1]: ns.pop()
    if m:=re.match(r'^#print axioms (\S+)',line):
        n=m[1]
        print(n if n.startswith('RectangularH3.') else '.'.join(ns+[n]))
PY
)
  lake env python3 "$B/h3-durable-restart/replay_unit.py" --project "$PWD" --source "$src" \
    --objects "$S/obj" --store "$B/h3-durable-restart/sealed" \
    --lock "$B/h3-recovery-tools/lean.lock" --recipe "$B/h3-publish-0243/replay-case3a-0243.sh" \
    --position SharedSpine:actual-native:old-Q "${args[@]}"
done
