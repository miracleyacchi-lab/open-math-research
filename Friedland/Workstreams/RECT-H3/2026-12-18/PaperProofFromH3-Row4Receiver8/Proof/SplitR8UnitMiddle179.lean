import SplitUnitRankTemplate168
import SplitR8UnitTable179
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split179
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r8MiddleCheck (i : Fin 26) : UnitListOK 593 316 39 27 (r8MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own8 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 8

theorem own8Val (i : Fin 39) : (own8 i).val=316+i.val := roster_number 8 i

def r8Block : UnitBlock (I:=Fin 26) (b:=66) own8 :=
  listedUnitBlock own8 own8Val r8MiddleReceipt r8MiddleCheck

theorem r8_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 26, Function.Surjective (((unitPoly r8Block E i).map (eval x)).mulVec) :=
  unitPoly_common r8Block E den hd

#print axioms listedUnitBlock
#print axioms r8MiddleCheck
#print axioms r8_unit_middle_common
end
end RectangularH3.SmallWide.Split179
