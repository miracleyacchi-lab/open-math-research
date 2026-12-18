import SplitUnitRankTemplate168
import SplitR4UnitTable175
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split175
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r4MiddleCheck (i : Fin 27) : UnitListOK 593 158 39 27 (r4MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own4 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 4

theorem own4Val (i : Fin 39) : (own4 i).val=158+i.val := roster_number 4 i

def r4Block : UnitBlock (I:=Fin 27) (b:=66) own4 :=
  listedUnitBlock own4 own4Val r4MiddleReceipt r4MiddleCheck

theorem r4_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 27, Function.Surjective (((unitPoly r4Block E i).map (eval x)).mulVec) :=
  unitPoly_common r4Block E den hd

#print axioms listedUnitBlock
#print axioms r4MiddleCheck
#print axioms r4_unit_middle_common
end
end RectangularH3.SmallWide.Split175
