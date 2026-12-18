import SplitUnitRankTemplate168
import SplitR5UnitTable176
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split176
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r5MiddleCheck (i : Fin 25) : UnitListOK 593 197 40 26 (r5MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own5 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 5

theorem own5Val (i : Fin 40) : (own5 i).val=197+i.val := roster_number 5 i

def r5Block : UnitBlock (I:=Fin 25) (b:=66) own5 :=
  listedUnitBlock own5 own5Val r5MiddleReceipt r5MiddleCheck

theorem r5_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 25, Function.Surjective (((unitPoly r5Block E i).map (eval x)).mulVec) :=
  unitPoly_common r5Block E den hd

#print axioms listedUnitBlock
#print axioms r5MiddleCheck
#print axioms r5_unit_middle_common
end
end RectangularH3.SmallWide.Split176
