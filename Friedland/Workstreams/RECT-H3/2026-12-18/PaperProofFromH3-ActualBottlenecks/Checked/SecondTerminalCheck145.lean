import SecondPackedReplay143

namespace RectangularH3.Second
open Matrix
variable {r c : ℕ} {K : Type*} [Field K] [DecidableEq K]

/-- Materialize the output once before testing the selected coordinate rows. -/
def packedIdentityOK (N : PackedMat r c K) (row : Fin c → Fin r) : Bool :=
  (List.finRange c).all (fun j =>
    (List.finRange c).all (fun k =>
      decide (packedView N (row j) k = if k = j then 1 else 0)))

theorem packedIdentityOK_spec (N : PackedMat r c K) (row : Fin c → Fin r)
    (hok : packedIdentityOK N row = true) (j k : Fin c) :
    packedView N (row j) k = if k = j then 1 else 0 := by
  unfold packedIdentityOK at hok
  have hj := List.all_eq_true.mp hok j (List.mem_finRange j)
  exact of_decide_eq_true (List.all_eq_true.mp hj k (List.mem_finRange k))

theorem packed_kernel_of_bool145 (M : PackedMat r c K)
    (steps : List (Fin r × Fin c × K))
    (hsteps : ∀ op ∈ steps, op.2.2 ≠ 0) (row : Fin c → Fin r)
    (hok : packedIdentityOK (packedReplay M steps) row = true) :
    ∀ v : Fin c → K, (packedView M).mulVec v = 0 → v = 0 :=
  packed_terminal_kernel_zero143 M steps hsteps row (packedIdentityOK_spec _ _ hok)
#print axioms packed_kernel_of_bool145
end RectangularH3.Second
