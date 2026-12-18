import Seat36NatExpr188
import Seat36ChartDonor15188
import Seat36ChartSuccessor15188

namespace RectangularH3.SmallWide.Split188.BindDonor15
open Matrix RectangularH3.SmallWide.RepChart153 RectangularH3.SmallWide.Split186
noncomputable section

abbrev C := Seat36.ticket15
abbrev A := (Raw.sharedResidues.submatrix C.owner id * normalizedFrame C.es (matrixOf Successor15.upper))ᵀ

set_option maxHeartbeats 5000000 in
private theorem checkLeft : ∀ i j : Fin 28,
    donorNat C Successor15.upper i (C.ed.symm (.inl j)) = digit Donor15.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 5000000 in
private theorem checkRight : ∀ i : Fin 28, ∀ j : Fin 14,
    donorNat C Successor15.upper i (C.ed.symm (.inr j)) = digit Donor15.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft A C.ed = matrixOf Donor15.pivot := by
  ext i j
  exact (donorNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkLeft i j))

theorem free_read : pivotRight A C.ed = matrixOf Donor15.free := by
  ext i j
  exact (donorNat_cast _ _ _ _).symm.trans (congrArg (fun a : Nat => (a : Q)) (checkRight i j))

theorem normal_def : pivotLeft A C.ed * matrixOf Donor15.upper = -pivotRight A C.ed := by
  rw [pivot_read, free_read]
  exact Donor15.normal_equation

theorem nonzero_pivot : (pivotLeft A C.ed).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse Donor15.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end
end RectangularH3.SmallWide.Split188.BindDonor15
