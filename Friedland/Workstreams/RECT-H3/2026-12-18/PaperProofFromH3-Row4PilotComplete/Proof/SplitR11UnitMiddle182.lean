import SplitUnitRankTemplate168
import SplitR11UnitTable182
import SplitR2UnitMiddle171
import SplitRosterPilot158
import EarlyCyclicPivotPlan97
import Mathlib.Tactic.FinCases

namespace RectangularH3.SmallWide.Split182
open Matrix MvPolynomial RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159
open RectangularH3.SmallWide.Split171
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split168 RectangularH3.SmallWide.Split169
noncomputable section

theorem r11MiddleCheck (i : Fin 28) : UnitListOK 593 434 40 26 (r11MiddleReceipt i) := by
  fin_cases i <;> constructor <;> decide +kernel

def own11 : Fin 40 ↪ Fin 593 := cyclicPivotLabel97 roster 11

theorem own11Val (i : Fin 40) : (own11 i).val=434+i.val := roster_number 11 i

def r11Block : UnitBlock (I:=Fin 28) (b:=66) own11 :=
  listedUnitBlock own11 own11Val r11MiddleReceipt r11MiddleCheck

theorem r11_unit_middle_common (E : Fin 40 ⊕ Fin 26 ≃ Fin 66)
    (den : MvPolynomial (RawVar 593 66) ℂ) (hd : den≠0) :
    ∃ x : RawVar 593 66 → ℂ, eval x den≠0 ∧
      ∀ i : Fin 28, Function.Surjective (((unitPoly r11Block E i).map (eval x)).mulVec) :=
  unitPoly_common r11Block E den hd

#print axioms listedUnitBlock
#print axioms r11MiddleCheck
#print axioms r11_unit_middle_common
end
end RectangularH3.SmallWide.Split182
