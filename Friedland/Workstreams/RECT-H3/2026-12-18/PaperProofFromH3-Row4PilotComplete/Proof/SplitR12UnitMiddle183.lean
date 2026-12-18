import SplitUnitRankTemplate168
import SplitR12UnitTable183
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split183
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r12MiddleCheck (i : Fin 23) : UnitListOK 593 474 39 27 (r12MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own12 : Fin 39 ↪ Fin 593 := cyclicPivotLabel97 roster 12

theorem own12Val (i : Fin 39) : (own12 i).val=474+i.val := roster_number 12 i

def r12Block : UnitBlock (I:=Fin 23) (b:=66) own12 :=
  listedUnitBlock own12 own12Val r12MiddleReceipt r12MiddleCheck

theorem r12_unit_middle_common (E : Fin 39 ⊕ Fin 27 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 23, Function.Surjective (((unitPoly r12Block E i).map (eval x)).mulVec) :=
  unitPoly_common r12Block E den hd

#print axioms listedUnitBlock
#print axioms r12MiddleCheck
#print axioms r12_unit_middle_common
end
end RectangularH3.SmallWide.Split183
