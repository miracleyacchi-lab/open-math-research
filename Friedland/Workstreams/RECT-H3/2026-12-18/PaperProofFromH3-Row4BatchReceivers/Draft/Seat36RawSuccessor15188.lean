import Seat36Raw188
import Seat36ChartSuccessor15188
import TwoTicketNormalize188
import Seat36Order188

namespace RectangularH3.SmallWide.Split188.RawSuccessor15
open Matrix RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Split186

abbrev label : Fin 43 → Fin 722 := Seat36.ticket15.succ
abbrev e : Fin 71 ≃ Fin 43 ⊕ Fin 28 := Seat36.ticket15.es

abbrev Z : Matrix (Fin 43) (Fin 71) Q :=
  Raw.sharedResidues.submatrix label id

set_option maxHeartbeats 4000000 in
private theorem checkPivotRead : ∀ i j : Fin 43,
    Raw.rawNat (label i).val (e.symm (.inl j)).val = digit Successor15.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkFreeRead : ∀ i : Fin 43, ∀ j : Fin 28,
    Raw.rawNat (label i).val (e.symm (.inr j)).val = digit Successor15.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft Z e = matrixOf Successor15.pivot := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkPivotRead i j)

theorem free_read : pivotRight Z e = matrixOf Successor15.free := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkFreeRead i j)

theorem normal_def :
    pivotLeft Z e * matrixOf Successor15.upper = -pivotRight Z e := by
  rw [pivot_read,free_read]
  exact Successor15.normal_equation

theorem nonzero_pivot : (pivotLeft Z e).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse Successor15.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end RectangularH3.SmallWide.Split188.RawSuccessor15
