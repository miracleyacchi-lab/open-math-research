import Seat36NatExpr188
import Seat36ChartTail15188
import Seat36ChartDonor15188

namespace RectangularH3.SmallWide.Split188.BindTail15
open Matrix RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split186
noncomputable section

abbrev C := Seat36.ticket15
abbrev A := (normalizedFrame C.ed (matrixOf Donor15.upper)).submatrix C.earlier id

set_option maxHeartbeats 5000000 in
private theorem checkLeft : ∀ i j : Fin 13,
    tailNat C Donor15.upper i (C.et.symm (.inl j)) = digit Tail15.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem checkRight : ∀ i : Fin 13, ∀ j : Fin 1,
    tailNat C Donor15.upper i (C.et.symm (.inr j)) = digit Tail15.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft A C.et = matrixOf Tail15.pivot := by
  ext i j
  exact (tailNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkLeft i j))

theorem free_read : pivotRight A C.et = matrixOf Tail15.free := by
  ext i j
  exact (tailNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkRight i j))

theorem normal_def : pivotLeft A C.et * matrixOf Tail15.upper = -pivotRight A C.et := by
  rw [pivot_read, free_read]
  exact Tail15.normal_equation

theorem nonzero_pivot : (pivotLeft A C.et).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse Tail15.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end
end RectangularH3.SmallWide.Split188.BindTail15
