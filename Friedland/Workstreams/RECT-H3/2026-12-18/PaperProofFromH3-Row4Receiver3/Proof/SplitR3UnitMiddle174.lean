import SplitUnitRankTemplate168
import SplitR3UnitTable174
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split174
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r3MiddleCheck (i : Fin 26) : UnitListOK 593 118 40 26 (r3MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own3 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 3

theorem own3Val (i : Fin 40) : (own3 i).val=118+i.val := roster_number 3 i

def r3Block : UnitBlock (I:=Fin 26) (b:=66) own3 :=
  listedUnitBlock own3 own3Val r3MiddleReceipt r3MiddleCheck

theorem r3_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 26, Function.Surjective (((unitPoly r3Block E i).map (eval x)).mulVec) :=
  unitPoly_common r3Block E den hd

#print axioms listedUnitBlock
#print axioms r3MiddleCheck
#print axioms r3_unit_middle_common
end
end RectangularH3.SmallWide.Split174
