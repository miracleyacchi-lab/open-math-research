import Gap2JointRow0
import Gap2PackedRow1
import Gap2PackedTile2
import Gap2PackedTile8
import Gap2PackedTile14
import Gap2PackedTile20
import Gap2PackedTile26
import Gap2PackedTile32
import Gap2PackedTile38
import Gap2PackedTile44
import Gap2PackedTile50
import Gap2PackedTile56
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
namespace RectangularH3.Gap2Legacy
open Matrix
theorem tiles_left_inverse : inverse * leading = 1 := by
  ext i j
  fin_cases i
  · exact row0 j
  · exact packed_row1 j
  · exact tile_remaining2 0 j
  · exact tile_remaining2 1 j
  · exact tile_remaining2 2 j
  · exact tile_remaining2 3 j
  · exact tile_remaining2 4 j
  · exact tile_remaining2 5 j
  · exact tile_remaining8 0 j
  · exact tile_remaining8 1 j
  · exact tile_remaining8 2 j
  · exact tile_remaining8 3 j
  · exact tile_remaining8 4 j
  · exact tile_remaining8 5 j
  · exact tile_remaining14 0 j
  · exact tile_remaining14 1 j
  · exact tile_remaining14 2 j
  · exact tile_remaining14 3 j
  · exact tile_remaining14 4 j
  · exact tile_remaining14 5 j
  · exact tile_remaining20 0 j
  · exact tile_remaining20 1 j
  · exact tile_remaining20 2 j
  · exact tile_remaining20 3 j
  · exact tile_remaining20 4 j
  · exact tile_remaining20 5 j
  · exact tile_remaining26 0 j
  · exact tile_remaining26 1 j
  · exact tile_remaining26 2 j
  · exact tile_remaining26 3 j
  · exact tile_remaining26 4 j
  · exact tile_remaining26 5 j
  · exact tile_remaining32 0 j
  · exact tile_remaining32 1 j
  · exact tile_remaining32 2 j
  · exact tile_remaining32 3 j
  · exact tile_remaining32 4 j
  · exact tile_remaining32 5 j
  · exact tile_remaining38 0 j
  · exact tile_remaining38 1 j
  · exact tile_remaining38 2 j
  · exact tile_remaining38 3 j
  · exact tile_remaining38 4 j
  · exact tile_remaining38 5 j
  · exact tile_remaining44 0 j
  · exact tile_remaining44 1 j
  · exact tile_remaining44 2 j
  · exact tile_remaining44 3 j
  · exact tile_remaining44 4 j
  · exact tile_remaining44 5 j
  · exact tile_remaining50 0 j
  · exact tile_remaining50 1 j
  · exact tile_remaining50 2 j
  · exact tile_remaining50 3 j
  · exact tile_remaining50 4 j
  · exact tile_remaining50 5 j
  · exact tile_remaining56 0 j
  · exact tile_remaining56 1 j
  · exact tile_remaining56 2 j
  · exact tile_remaining56 3 j
  · exact tile_remaining56 4 j
theorem tiles_det_ne_zero : leading.det ≠ 0 := by
  have h := congrArg Matrix.det tiles_left_inverse
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hz
  rw [hz, mul_zero] at h
  exact (by decide : (0 : ZMod 1009) ≠ 1) h
#print axioms tiles_left_inverse
#print axioms tiles_det_ne_zero
end RectangularH3.Gap2Legacy
