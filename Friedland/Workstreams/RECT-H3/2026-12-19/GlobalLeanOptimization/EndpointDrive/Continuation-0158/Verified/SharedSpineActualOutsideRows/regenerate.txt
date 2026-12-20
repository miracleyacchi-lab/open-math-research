#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
export LEAN_PATH="$S/obj:$B/h3-shared-spine-arithmetic/obj:${LEAN_PATH:-}"
if (( $# > 1 )); then mods=("${@:2}"); else
  mods=(SharedSpineActualContactKernelGap SharedSpineActualContactCoefficient SharedSpinePolynomialRankExtend SharedSpineRawNormalRankExtend SharedSpineContactActualTwoMaxima SharedSpineActualProjectedPureRaw SharedSpineActualProjectedPureContact SharedSpineActualPureRadical SharedSpineActualRawNormalTensor SharedSpineActualNativeJ SharedSpineActualNativeAllPure SharedSpineActualTwoMaximaExist SharedSpineActualNativeAnnihilator SharedSpineRawPairNormalQuotient SharedSpineActualContactRawReadback SharedSpineActualOutsideSpan)
fi
for m in "${mods[@]}"; do
  src="$S/$m.lean"
  if find "$R/sealed" -mindepth 2 -maxdepth 2 -path "*/$m.lean" -print0 |
    xargs -0 -r -I{} bash -c 'test -s "$(dirname "$1")/receipt.json" && cmp -s "$1" "$2" && printf x' _ {} "$src" | grep -q x
  then continue; fi
  args=()
  while IFS= read -r d; do args+=(--decl "$d"); done < <(python3 - "$src" <<'PY2'
import re,sys
ns=[]
for line in open(sys.argv[1]):
    if m:=re.match(r'^namespace ([^\s]+)\s*$',line): ns.append(m[1])
    if m:=re.match(r'^end ([^\s]+)\s*$',line):
        if ns and ns[-1]==m[1]: ns.pop()
    if m:=re.match(r'^#print axioms ([^\s]+)',line):
        n=m[1]
        print(n if n.startswith('RectangularH3.') else '.'.join(ns+[n]))
PY2
)
  while IFS= read -r dep; do
    for f in "$S/obj/$dep.olean" "$B/h3-shared-spine-arithmetic/obj/$dep.olean"; do
      if [[ -s "$f" ]]; then args+=(--input "$f"); break; fi
    done
  done < <(sed -n 's/^import \([^ ]*\)$//p' "$src")
  lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$src" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-native-contact-0130.sh" --position SharedSpine:actual-native:fixed-P "${args[@]}"
done
