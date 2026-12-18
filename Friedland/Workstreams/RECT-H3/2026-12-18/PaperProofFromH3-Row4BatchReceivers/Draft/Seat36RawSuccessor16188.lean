import Seat36Raw188
import Seat36ChartSuccessor16188
import TwoTicketNormalize188
import Seat36Order188

namespace RectangularH3.SmallWide.Split188.RawSuccessor16
open Matrix RectangularH3.SmallWide.RepChart153
open RectangularH3.SmallWide.Split186

abbrev label : Fin 42 → Fin 722 := Seat36.ticket16.succ
abbrev e : Fin 71 ≃ Fin 42 ⊕ Fin 29 := Seat36.ticket16.es

abbrev Z : Matrix (Fin 42) (Fin 71) Q :=
  Raw.sharedResidues.submatrix label id

set_option maxHeartbeats 4000000 in
private theorem checkPivotRead : ∀ i j : Fin 42,
    Raw.rawNat (label i).val (e.symm (.inl j)).val = digit Successor16.pivot i.val j.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
private theorem checkFreeRead : ∀ i : Fin 42, ∀ j : Fin 29,
    Raw.rawNat (label i).val (e.symm (.inr j)).val = digit Successor16.free i.val j.val := by
  decide +kernel

theorem pivot_read : pivotLeft Z e = matrixOf Successor16.pivot := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkPivotRead i j)

theorem free_read : pivotRight Z e = matrixOf Successor16.free := by
  ext i j
  exact congrArg (fun a : Nat => (a : Q)) (checkFreeRead i j)

theorem normal_def :
    pivotLeft Z e * matrixOf Successor16.upper = -pivotRight Z e := by
  rw [pivot_read,free_read]
  exact Successor16.normal_equation

theorem nonzero_pivot : (pivotLeft Z e).det ≠ 0 := by
  have : Fact (1 < (65521 : Nat)) := ⟨by decide⟩
  rw [pivot_read]
  exact det_ne_of_rightInverse Successor16.pivot_has_right_inverse

#print axioms normal_def
#print axioms nonzero_pivot
end RectangularH3.SmallWide.Split188.RawSuccessor16
