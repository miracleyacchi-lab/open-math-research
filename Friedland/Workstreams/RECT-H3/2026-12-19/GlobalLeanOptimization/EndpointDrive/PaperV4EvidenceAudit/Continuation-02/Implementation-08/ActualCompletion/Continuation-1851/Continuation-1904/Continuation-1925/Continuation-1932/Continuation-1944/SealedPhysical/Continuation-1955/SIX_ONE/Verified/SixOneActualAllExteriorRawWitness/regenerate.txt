#!/usr/bin/env bash
set -eu
B=$1; shift; D=$B/h3-next-physical/FIRSTAXES; R=$B/h3-durable-restart; O=$B/h3-band-rehydrate/obj
m=$1; shift
a=()
for q in "$@"; do
  case "$q" in
  +*) a+=(--decl "RectangularH3.FirstAxes.SixOne.${q:1}");;
  *) a+=(--input "$O/$q.olean");;
  esac
done
python3 "$R/replay_unit.py" --project "$PWD" --source "$D/$m.lean" --objects "$O" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$D/replay-six-one-module.sh" --position "FIRSTAXES:full-receiver:$m" "${a[@]}" > "$D/$m.native.log" 2>&1
