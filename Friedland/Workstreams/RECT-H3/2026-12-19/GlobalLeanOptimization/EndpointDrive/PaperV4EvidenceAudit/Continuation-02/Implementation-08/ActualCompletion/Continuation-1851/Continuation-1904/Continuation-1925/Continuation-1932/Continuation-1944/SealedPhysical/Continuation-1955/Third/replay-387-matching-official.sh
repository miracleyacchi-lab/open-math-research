#!/usr/bin/env bash
set -euo pipefail
B=$1; W=$B/h3-third-legacy-exact; R=$B/h3-durable-restart; C=$B/h3-third-geometry-rehydrate; F=$W/matching-pinned
D=$B/h3-restored-v4/Friedland/Workstreams/RECT-H3/2026-12-19/GlobalLeanOptimization/EndpointDrive
export LEAN_PATH="$W/obj:$C/obj:$R/obj:$B/h3-recovery-publish/ThirdGap:$B/h3-g29-rehydrate/obj:$B/h3-band-rehydrate/obj:$LEAN_PATH"
m=ThirdOfficialAfterRestored387Matching
x=$D/G29RoleAndThirdPacketDispatch/ThirdMatchingResidueNext.lean
y=$D/G29KrylovAndActualPhase/Checked/ThirdMatchingResidueActualNext.lean
test "$(git hash-object "$F/MatchingSliceLocal104.lean")" = 702aa0f9c2fca17b05a410f505c9c3801625e2f1
test "$(git hash-object "$F/MatchingSliceGeometry104.lean")" = ddc28c0ea50ed0c2063bfa06e4be5e8a7e917788
test "$(git hash-object "$F/ThirdCanonicalMatching104.lean")" = 6046f7be2987e9975fd5ba960f2c79472db7d44c
{ printf '%s\n' 'import ThirdOfficialAfterRestored387Ends' 'import SliceOpen' 'import PacketTarget' 'import Mathlib.Logic.Equiv.Fin.Rotate' 'import Mathlib.Data.Nat.ModEq' 'import Mathlib.Tactic.Ring' 'import Mathlib.Algebra.Order.Floor.Div' 'import Mathlib.Tactic.ByContra' 'import Lean.Elab.Tactic.Omega';
  sed '/^import /d' "$F/MatchingSliceLocal104.lean" "$F/MatchingSliceGeometry104.lean"
  awk '/^theorem third_canonical_twice_lt104/{exit} !/^import /{print}' "$F/ThirdCanonicalMatching104.lean"
  printf 'end RectangularH3.EarlyTransport46\n'
  sed '/^import /d' "$x" "$y"
  cat "$F/ThirdMatchingClosure.tail.lean"
} > "$W/src/$m.lean"
python3 "$R/replay_unit.py" --project "$PWD" --source "$W/src/$m.lean" --objects "$W/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$W/replay-387-matching-official.sh" --position ThirdGap:official-H3-Ends-exclude-387-and-matching   --input "$x" --input "$y" --input "$F/MatchingSliceLocal104.lean" --input "$F/MatchingSliceGeometry104.lean"   --input "$F/ThirdCanonicalMatching104.lean" --input "$F/ThirdMatchingClosure.tail.lean"   --input "$W/obj/ThirdOfficialAfterRestored387Ends.olean" --input "$W/obj/SliceOpen.olean" --input "$B/h3-g29-rehydrate/obj/PacketTarget.olean"   --decl RectangularH3.EarlyTransport46.third_actual_matching_residue_grid_next   --decl RectangularH3.Backwards107.official_after_finite_negative_387_and_matching_ends_next   --decl RectangularH3.Backwards107.remaining_third_matching_residue_next
