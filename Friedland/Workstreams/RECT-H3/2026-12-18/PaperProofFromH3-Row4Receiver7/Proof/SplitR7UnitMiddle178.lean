import SplitUnitRankTemplate168
import SplitR7UnitTable178
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split178
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r7MiddleCheck (i : Fin 25) : UnitListOK 593 276 40 26 (r7MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own7 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 7

theorem own7Val (i : Fin 40) : (own7 i).val=276+i.val := roster_number 7 i

def r7Block : UnitBlock (I:=Fin 25) (b:=66) own7 :=
  listedUnitBlock own7 own7Val r7MiddleReceipt r7MiddleCheck

theorem r7_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 25, Function.Surjective (((unitPoly r7Block E i).map (eval x)).mulVec) :=
  unitPoly_common r7Block E den hd

#print axioms listedUnitBlock
#print axioms r7MiddleCheck
#print axioms r7_unit_middle_common
end
end RectangularH3.SmallWide.Split178
