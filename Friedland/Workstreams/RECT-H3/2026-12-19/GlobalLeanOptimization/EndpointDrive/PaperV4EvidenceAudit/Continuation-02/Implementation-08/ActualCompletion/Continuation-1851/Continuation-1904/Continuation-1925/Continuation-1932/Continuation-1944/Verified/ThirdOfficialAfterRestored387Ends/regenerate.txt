#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; C=$B/h3-third-geometry-rehydrate
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
test "$(git hash-object "$W/OfficialCore107.pin.lean")" = f6fd549404b6b9717cd4785c61c97470c2fb4625
test "$(git hash-object "$W/Reuse107.pin.lean")" = 7c78ac186f3475bc27c4a8411d8987292520b46e
{ printf 'import ThirdHistoricalNegative387RestoredClosed\n'; cat "$W/OfficialCore107.pin.lean";
  printf '\nnamespace RectangularH3.Backwards107\n';
  sed -n '/^def afterHit /,/^theorem union_valid /{ /^theorem union_valid /d; p; }' "$W/Reuse107.pin.lean";
  printf 'end RectangularH3.Backwards107\n';
  awk '/^namespace/{go=1} /^theorem all_after_finite_negative_387_cells_next/{exit} go {print}' "$W/src/ThirdOfficialAfterRestored387.lean";
  printf 'end RectangularH3.Backwards107\n';
} > "$W/src/ThirdOfficialAfterRestored387Ends.lean"
P=""
for d in "$W/obj" "$C/obj" "$R/obj" "$B/h3-band-rehydrate/obj"; do if [ -s "$d/Plateau.olean" ];then P="$d/Plateau.olean";break;fi;done
test -n "$P"
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/ThirdOfficialAfterRestored387Ends.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-387-official-ends.sh" --position ThirdGap:official-H3-Ends-exclude-387 --input "$W/OfficialCore107.pin.lean" --input "$W/Reuse107.pin.lean" --input "$W/obj/ThirdHistoricalNegative387RestoredClosed.olean" --input "$P" --decl RectangularH3.Backwards107.official_after_finite_negative_387_ends_next
