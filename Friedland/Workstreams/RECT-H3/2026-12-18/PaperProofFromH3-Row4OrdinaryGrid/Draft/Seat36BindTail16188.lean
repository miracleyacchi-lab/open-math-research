import Seat36NatExpr188
import Seat36ChartTail16188
import Seat36ChartDonor16188

namespace RectangularH3.SmallWide.Split188.BindTail16
open Matrix RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split186
noncomputable section

abbrev C := Seat36.ticket16
abbrev A := (normalizedFrame C.ed (matrixOf Donor16.upper)).submatrix C.earlier id

set_option maxHeartbeats 5000000 in
private theorem checkLeft : ∀ i j : Fin 11,
    tailNat C Donor16.upper i (C.et.symm (.inl j)) = digit Tail16.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem checkRight : ∀ i : Fin 11, ∀ j : Fin 3,
    tailNat C Donor16.upper i (C.et.symm (.inr j)) = digit Tail16.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft A C.et = matrixOf Tail16.pivot := by
  ext i j
  exact (tailNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkLeft i j))

theorem free_read : pivotRight A C.et = matrixOf Tail16.free := by
  ext i j
  exact (tailNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkRight i j))

theorem normal_def : pivotLeft A C.et * matrixOf Tail16.upper = -pivotRight A C.et := by
  rw [pivot_read, free_read]
  exact Tail16.normal_equation

theorem nonzero_pivot : (pivotLeft A C.et).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse Tail16.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end
end RectangularH3.SmallWide.Split188.BindTail16
