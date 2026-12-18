import SplitPilotFixedThird161
import SplitReadback158

namespace RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.Packet RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split159
open Matrix MvPolynomial
noncomputable section

abbrev Slot09Index := (Fin 2 ⊕ Fin 13) ⊕ Fin 12

/-- The left factor carries the two units and thirteen independent
combinations. On the right are exactly the twelve ordinary rows. -/
def ticketOfIndex : Slot09Index → Slot09Ticket
  | .inl (.inl u) => if u.val=0 then .eval else .earlier
  | .inl (.inr j) => .combination j
  | .inr j => .completion j

theorem unitMark_exact (u : Fin 2) :
    (roster ⟨donor,unit u⟩).val=529-u.val := by
  calc
    _ = p donor+(unit u).val := roster_number donor (unit u)
    _ = _ := by
      change 513+(16-u.val)=529-u.val
      have := u.isLt
      omega

/-- Middle row read from the actual physical ticket. In particular the
earlier unit reads label 528 in the middle but still label 529 on the
third axis; it is not the ordinary tensor at label 528. -/
def slot09Middle (y : ListOf 593 66) (E : Fin 26 ⊕ Fin 14 ≃ Fin 40)
    (H : Matrix (Fin 66) (Fin 26) ℂ) : Slot09Ticket → Coords 66
  | .eval => y (roster ⟨donor,evalLabel⟩)
  | .earlier => y (roster ⟨donor,earlyLabel⟩)
  | .combination j =>
    let Y := labels y (lab roster donor)
    vecMul (coreMask 15 (donorFrame E (Y*H) (survivor j))) Y
  | .completion j => y (completion j)

/-- Literal row readback identifies every one of the 27 concrete tickets
with the same middle coefficient architecture as the reverse step and
the same third evaluation used by the fixed polynomial quotient. -/
theorem literal_slot09_index_readback (y : ListOf 593 66)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (H : Matrix (Fin 66) (Fin 26) ℂ) :
    let Y := labels y (lab roster donor)
    let use := fun j : Fin 13 => coreMask 15 (donorFrame E (Y*H) (survivor j))
    (∀ u : Fin 2,
      slot09Middle y E H (ticketOfIndex (.inl (.inl u))) =
        vecMul (Pi.single (unit u) 1) Y ∧
      (receiptOutside (physicalOccupancy (ticketOfIndex (.inl (.inl u))))).val=529) ∧
    (∀ j : Fin 13,
      slot09Middle y E H (ticketOfIndex (.inl (.inr j)))=vecMul (use j) Y ∧
      (receiptOutside (physicalOccupancy (ticketOfIndex (.inl (.inr j))))).val=529) ∧
    ∀ j : Fin 12,
      slot09Middle y E H (ticketOfIndex (.inr j))=y (completion j) ∧
      receiptOutside (physicalOccupancy (ticketOfIndex (.inr j)))=completion j := by
  refine ⟨fun u => ⟨?_,?_⟩,fun _ => ⟨rfl,receipt_eval_exact⟩,
    fun j => ⟨rfl,receipt_completion_exact j⟩⟩
  · calc
      _ = (labels y (lab roster donor)).row (unit u) := by fin_cases u <;> rfl
      _ = _ := (Matrix.single_one_vecMul (m:=Fin 40)
        (unit u) (labels y (lab roster donor))).symm
  · fin_cases u <;> exact receipt_eval_exact

/-- Literal third marks agree exactly with the middle coefficient and
completion indices of the unconditional one-seat chart, not just up to
a cast or an independently assigned coordinate. -/
theorem ticketEval_readback (j : Slot09Index) :
    receiptOutside (physicalOccupancy (ticketOfIndex j)) =
      Sum.elim (fun _ : Fin 2 ⊕ Fin 13 => lab roster donor evalLabel) completion j := by
  rcases j with (u|t)|(j)
  · fin_cases u <;> rfl
  · rfl
  · exact receipt_completion_exact j

/-- One chart witnesses the exact fixed third placement for the same
coefficient index on which the middle induction produces its 27 axes. -/
theorem literal_slot09_index_third (E : Fin 79 ⊕ Fin 39 ≃ Fin 118) :
    ∃ p : RawVar 593 118 → ℂ,
      (pivotBlock E ((markRows (b:=118) thirdHead).map (eval p))).det=1 ∧
      ∀ j : Slot09Index,
      vecMul (fun l => eval p (slot09ThirdRow (ticketOfIndex j) l))
        ((polyHead E (markRows thirdHead)).map (eval p))=axis (⟨9,by decide⟩ : Fin 39) := by
  obtain ⟨p,hp,h⟩ := literal_slot09_fixed_third E
  exact ⟨p,hp,fun j => h (ticketOfIndex j)⟩

#print axioms ticketEval_readback
#print axioms literal_slot09_index_readback
#print axioms literal_slot09_index_third
end
end RectangularH3.SmallWide.Split160.Pilot09

