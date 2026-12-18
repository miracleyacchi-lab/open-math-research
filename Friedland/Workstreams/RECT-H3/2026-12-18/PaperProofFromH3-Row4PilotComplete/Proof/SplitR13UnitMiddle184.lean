import SplitUnitRankTemplate168
import SplitR13UnitTable184
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split184
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r13MiddleCheck (i : Fin 29) : UnitListOK 593 513 40 26 (r13MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own13 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 13

theorem own13Val (i : Fin 40) : (own13 i).val=513+i.val := roster_number 13 i

def r13Block : UnitBlock (I:=Fin 29) (b:=66) own13 :=
  listedUnitBlock own13 own13Val r13MiddleReceipt r13MiddleCheck

theorem r13_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 29, Function.Surjective (((unitPoly r13Block E i).map (eval x)).mulVec) :=
  unitPoly_common r13Block E den hd

#print axioms listedUnitBlock
#print axioms r13MiddleCheck
#print axioms r13_unit_middle_common
end
end RectangularH3.SmallWide.Split184
