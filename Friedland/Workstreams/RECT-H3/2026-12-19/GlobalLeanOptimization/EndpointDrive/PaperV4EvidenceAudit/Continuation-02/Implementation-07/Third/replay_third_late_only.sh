#!/usr/bin/env bash
set -euo pipefail
# Run via lake env. Arguments: packet directory, object dir, sealed dir, shared lock.
d="$(cd "$1" && pwd)"
objects="$(realpath "$2")"
sealed="$(realpath -m "$3")"
lock="$(realpath -m "$4")"
cd "${H3_PROJECT_ROOT:-$PWD}"
test -f lake-manifest.json
test -f "$objects/ThirdNumericAllocationPilotNext.olean"
while IFS=$'\t' read -r module decl position; do
  [[ "$module" == ThirdAllocA27* || "$module" == ThirdAllocA29* ]] || continue
  inputs=(--input "$d/ThirdNumericAllocationPilotNext.lean"
          --input "$objects/ThirdNumericAllocationPilotNext.olean")
  if [ "$position" = "append-only" ]; then
    while read -r _ m; do
      inputs+=(--input "$d/ThirdGap160/$m.lean" --input "$objects/$m.olean")
    done < <(grep '^import ' "$d/ThirdGap160/$module.lean")
  fi
  python3 "$d/replay_unit.py" --project "$PWD" --source "$d/ThirdGap160/$module.lean" \
    --objects "$objects" --store "$sealed" --lock "$lock" --recipe "$d/split_third_residual.py" \
    --position "$module:$position" --decl "$decl" "${inputs[@]}"
done < "$d/ThirdGap160/queue.tsv"
