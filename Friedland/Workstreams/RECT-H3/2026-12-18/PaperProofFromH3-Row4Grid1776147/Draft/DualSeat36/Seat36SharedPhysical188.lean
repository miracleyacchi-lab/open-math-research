import Seat36Physical188
import Seat36RawSuccessor15188
import Seat36RawSuccessor16188
import SplitModLift155

namespace RectangularH3.SmallWide.Split188.Seat36
open Matrix RectangularH3.Packet
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split186
open RectangularH3.SmallWide.SplitReverse153 RectangularH3.SmallWide.RepChart153

noncomputable section

abbrev sharedComplex : ListOf 722 71 := Raw.sharedY.map (Int.castRingHom ℂ)

/-- A successor pivot on our particular common integer mark matrix
is checked in the residue field, then lifted without solving any
complex kernel equations. -/
theorem shared_successor_pivot {h w : ℕ}
    (succ : Fin h → Fin 722) (E : Fin 71 ≃ Fin h ⊕ Fin w)
    (hm : (pivotLeft (Raw.sharedResidues.submatrix succ id) E).det ≠ 0) :
    (pivotLeft (labels sharedComplex succ) E).det ≠ 0 := by
  let P : Matrix (Fin h) (Fin h) ℤ := pivotLeft (Raw.sharedY.submatrix succ id) E
  have he : (P.map (Int.castRingHom Q)).det ≠ 0 := by
    change (pivotLeft ((Raw.sharedY.map (Int.castRingHom Q)).submatrix succ id) E).det ≠ 0
    rw [Raw.shared_reduction]
    exact hm
  exact det_nonzero_cast_of_mod (F := ℂ) P he

theorem shared_physical16 (z : ListOf 722 128) (u : Fin 3) :
    box (axis (1 : Fin 17)) (ticket16.eval (Matrix.of sharedComplex) u) (z (lab roster 16 v16)) ∈
      sameRaw roster next addr sharedComplex z :=
  physical16 sharedComplex z (shared_successor_pivot ticket16.succ ticket16.es RawSuccessor16.nonzero_pivot) u

theorem shared_physical15 (z : ListOf 722 128) (u : Fin 1) :
    box (axis (1 : Fin 17)) (ticket15.eval (Matrix.of sharedComplex) u) (z (lab roster 15 v15)) ∈
      sameRaw roster next addr sharedComplex z :=
  physical15 sharedComplex z (shared_successor_pivot ticket15.succ ticket15.es RawSuccessor15.nonzero_pivot) u

#print axioms shared_successor_pivot
#print axioms shared_physical16
#print axioms shared_physical15

end
end RectangularH3.SmallWide.Split188.Seat36
