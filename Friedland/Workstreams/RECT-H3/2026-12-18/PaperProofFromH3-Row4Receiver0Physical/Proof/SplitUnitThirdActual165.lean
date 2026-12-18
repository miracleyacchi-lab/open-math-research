import SplitUnitThirdRuns165
import SplitUnitThirdTable165
import SplitNestedTicket164

namespace RectangularH3.SmallWide.Split165
open RectangularH3.Packet
open RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159 RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split162.Pilot
open RectangularH3.SmallWide.Split163 RectangularH3.SmallWide.Split164
open Matrix
noncomputable section

set_option maxHeartbeats 1000000 in
/-- The compact affine expansion agrees *in order* with the literal
third receipt used by the already ordered middle semantic rule table. -/
theorem unit_third_labels_receipt (s : Fin 30) : unitThirdLabels s=receiptThird s := by
  fin_cases s <;> decide +kernel

theorem unit_third_mark_receipt (s : Fin 30) (j : Fin 27) :
    (unitThirdMark s j).val=(receiptThird s)[j.val]! := by
  let h : j.val<(unitThirdLabels s).length := (unit_third_labels_length s).symm ▸ j.isLt
  have he := unit_third_labels_receipt s
  have h' : j.val<(receiptThird s).length := he ▸ h
  change (unitThirdLabels s)[j.val]'h=(receiptThird s)[j.val]!
  exact (List.getElem_of_eq he h).trans (getElem!_pos (receiptThird s) j.val h').symm

theorem unit_third_slot_exact (s : Fin 30) :
    unitThirdSlot s=slots s := by
  fin_cases s <;> rfl

def unitThirdExterior (s : Fin 30) (j : Fin 27) : Exterior roster next 0 :=
  ⟨unitThirdMark s j,raw_nested_exterior (unitThirdMark s j)
    (unit_third_mark_facts s j).1 (unit_third_mark_facts s j).2.1⟩

/-- Keeps one's chosen full third tuple unchanged, with the receiver-seat
index and each row index exactly those used by unitMarks. No replacing
a pure derivative's third mark by its middle mark is permitted here. -/
theorem unit_third_factor_of_full
    (z : ListOf 593 118) (G : Matrix (Fin 118) (Fin 39) ℂ)
    (hfull : ∀ t : Exterior roster next 0,vecMul (z t.val) G=axis (thirdAssigned 0 t.val))
    (s : Fin 30) (j : Fin 27) :
    vecMul (z (unitThirdMark s j)) G=axis (slots s) := by
  have h := hfull (unitThirdExterior s j)
  change vecMul (z (unitThirdMark s j)) G=axis (thirdAssigned 0 (unitThirdMark s j)) at h
  rw [(unit_third_mark_facts s j).2.2,unit_third_slot_exact] at h
  exact h

#print axioms unit_third_labels_receipt
#print axioms unit_third_mark_receipt
#print axioms unit_third_factor_of_full
end
end RectangularH3.SmallWide.Split165

