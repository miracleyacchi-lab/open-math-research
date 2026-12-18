import SplitUnitRankTemplate168
import SplitR6UnitTable177
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split177
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r6MiddleCheck (i : Fin 28) : UnitListOK 593 237 39 27 (r6MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own6 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 6

theorem own6Val (i : Fin 39) : (own6 i).val=237+i.val := roster_number 6 i

def r6Block : UnitBlock (I:=Fin 28) (b:=66) own6 :=
  listedUnitBlock own6 own6Val r6MiddleReceipt r6MiddleCheck

theorem r6_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 28, Function.Surjective (((unitPoly r6Block E i).map (eval x)).mulVec) :=
  unitPoly_common r6Block E den hd

#print axioms listedUnitBlock
#print axioms r6MiddleCheck
#print axioms r6_unit_middle_common
end
end RectangularH3.SmallWide.Split177
