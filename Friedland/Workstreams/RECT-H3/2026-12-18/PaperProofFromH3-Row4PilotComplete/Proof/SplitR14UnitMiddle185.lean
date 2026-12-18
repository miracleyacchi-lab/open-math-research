import SplitUnitRankTemplate168
import SplitR14UnitTable185
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split185
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r14MiddleCheck (i : Fin 28) : UnitListOK 593 553 40 26 (r14MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own14 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 14

theorem own14Val (i : Fin 40) : (own14 i).val=553+i.val := roster_number 14 i

def r14Block : UnitBlock (I:=Fin 28) (b:=66) own14 :=
  listedUnitBlock own14 own14Val r14MiddleReceipt r14MiddleCheck

theorem r14_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 28, Function.Surjective (((unitPoly r14Block E i).map (eval x)).mulVec) :=
  unitPoly_common r14Block E den hd

#print axioms listedUnitBlock
#print axioms r14MiddleCheck
#print axioms r14_unit_middle_common
end
end RectangularH3.SmallWide.Split185
