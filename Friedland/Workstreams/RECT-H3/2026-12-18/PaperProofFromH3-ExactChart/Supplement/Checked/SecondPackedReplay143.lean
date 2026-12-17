import SecondReplay143
import Init.Data.Vector.OfFn

namespace RectangularH3.Second
open Matrix
variable {r c : ℕ} {K : Type*} [Field K]

abbrev PackedMat (r c : ℕ) (K : Type*) := Vector (Vector K c) r
def packedView (M : PackedMat r c K) : Matrix (Fin r) (Fin c) K :=
  fun i j => (M.get i).get j
def packMat (M : Matrix (Fin r) (Fin c) K) : PackedMat r c K :=
  Vector.ofFn fun i => Vector.ofFn fun j => M i j

omit [Field K] in
@[simp]
theorem packedView_packMat (M : Matrix (Fin r) (Fin c) K) :
    packedView (packMat M) = M := by
  ext i j
  simp [packedView, packMat, Vector.get]
  congr 1

/-- Materialize each reduced row at each pivot, avoiding nested functional
matrix expressions during concrete evaluation. -/
def packedReduce (M : PackedMat r c K) (i : Fin r) (j : Fin c) (scale : K) :
    PackedMat r c K := packMat (reduceAt (packedView M) i j scale)
def packedReplay (M : PackedMat r c K) : List (Fin r × Fin c × K) → PackedMat r c K
  | [] => M
  | (i,j,v)::ops => packedReplay (packedReduce M i j v) ops

theorem packedReplay_spec (M : PackedMat r c K) (ops : List (Fin r × Fin c × K)) :
    packedView (packedReplay M ops) = replayReduced (packedView M) ops := by
  induction ops generalizing M with
  | nil => rfl
  | cons op ops ih =>
    obtain ⟨i,j,v⟩ := op
    simp [packedReplay, replayReduced, packedReduce, ih]

theorem packed_terminal_kernel_zero143
    (M : PackedMat r c K) (steps : List (Fin r × Fin c × K))
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0)
    (row : Fin c → Fin r)
    (hrows : ∀ j k, packedView (packedReplay M steps) (row j) k =
      if k = j then 1 else 0) :
    ∀ v : Fin c → K, (packedView M).mulVec v = 0 → v = 0 := by
  apply replay_full_column_kernel_zero (packedView M) steps hsteps row
  rwa [← packedReplay_spec]
#print axioms packed_terminal_kernel_zero143
end RectangularH3.Second
