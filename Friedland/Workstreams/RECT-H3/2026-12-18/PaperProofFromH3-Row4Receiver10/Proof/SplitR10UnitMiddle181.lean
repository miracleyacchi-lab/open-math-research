import SplitUnitRankTemplate168
import SplitR10UnitTable181
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split181
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r10MiddleCheck (i : Fin 25) : UnitListOK 593 395 39 27 (r10MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own10 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 10

theorem own10Val (i : Fin 39) : (own10 i).val=395+i.val := roster_number 10 i

def r10Block : UnitBlock (I:=Fin 25) (b:=66) own10 :=
  listedUnitBlock own10 own10Val r10MiddleReceipt r10MiddleCheck

theorem r10_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 25, Function.Surjective (((unitPoly r10Block E i).map (eval x)).mulVec) :=
  unitPoly_common r10Block E den hd

#print axioms listedUnitBlock
#print axioms r10MiddleCheck
#print axioms r10_unit_middle_common
end
end RectangularH3.SmallWide.Split181
