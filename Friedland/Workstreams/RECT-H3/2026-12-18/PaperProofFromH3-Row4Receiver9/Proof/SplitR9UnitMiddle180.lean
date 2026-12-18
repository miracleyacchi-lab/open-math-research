import SplitUnitRankTemplate168
import SplitR9UnitTable180
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split180
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r9MiddleCheck (i : Fin 26) : UnitListOK 593 355 40 26 (r9MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own9 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 9

theorem own9Val (i : Fin 40) : (own9 i).val=355+i.val := roster_number 9 i

def r9Block : UnitBlock (I:=Fin 26) (b:=66) own9 :=
  listedUnitBlock own9 own9Val r9MiddleReceipt r9MiddleCheck

theorem r9_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 26, Function.Surjective (((unitPoly r9Block E i).map (eval x)).mulVec) :=
  unitPoly_common r9Block E den hd

#print axioms listedUnitBlock
#print axioms r9MiddleCheck
#print axioms r9_unit_middle_common
end
end RectangularH3.SmallWide.Split180
