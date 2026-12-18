import PairedOrdinaryUnit0186
import SplitR2UnitMiddle171

namespace RectangularH3.SmallWide.Paired186.Ordinary
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split160
open RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split171
noncomputable section

theorem middle00_checked : UnitListOK 689 0 43 28 midReceipt00 := by
  constructor <;> decide +kernel

def unit00 : UnitBlock (I:=Unit) (b:=71) (cyclicPivotLabel97 roster (0 : Fin 16)) :=
  listedUnitBlock (cyclicPivotLabel97 roster (0 : Fin 16))
    (fun _ => rfl) (fun _ => midReceipt00) (fun _ => middle00_checked)

theorem unit00_label (j : Fin 28) : unit00.labels () j=mid00 j := by
  apply Fin.ext
  have hj : j.val<midReceipt00.length := Nat.lt_of_lt_of_eq j.isLt middle00_checked.length_eq.symm
  change midReceipt00[j.val]'hj=(midReceipt00[j.val]!)%689
  rw [getElem!_pos midReceipt00 j.val hj, Nat.mod_eq_of_lt (unitList_get middle00_checked j).1]

theorem unit00_local_rank (E : Fin 43 ⊕ Fin 28 ≃ Fin 71) :
    ∃ x : RawVar 689 71 → ℂ, Function.Surjective (((unitPoly unit00 E ()).map (eval x)).mulVec) :=
  unitPoly_local unit00 E ()

theorem unit00_exact_col (E : Fin 43 ⊕ Fin 28 ≃ Fin 71) (x : RawVar 689 71 → ℂ) (j : Fin 28) :
    ((unitPoly unit00 E ()).map (eval x)).col j =
      vecMul (fun l => x (mid00 j,l))
        ((polyHead E (markRows (cyclicPivotLabel97 roster (0 : Fin 16)))).map (eval x)) := by
  rw [←unit00_label j]
  exact unitPoly_col unit00 E () x j

#print axioms unit00_local_rank
#print axioms unit00_exact_col
end
end RectangularH3.SmallWide.Paired186.Ordinary
