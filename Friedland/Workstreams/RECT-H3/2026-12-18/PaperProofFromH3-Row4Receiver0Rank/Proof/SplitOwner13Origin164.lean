import SplitOwner13Family164
import SplitFixedPhysical161
import SplitOrdinary161

namespace RectangularH3.SmallWide.Split164
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154 RectangularH3.SmallWide.Split158
open RectangularH3.SmallWide.Split158.Pilot RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160.Pilot09 RectangularH3.SmallWide.Split161
open RectangularH3.SmallWide.Split160
open Matrix
noncomputable section

def ntail (h : Fin 6) : Fin (tails donor) := ⟨h.val,by change h.val<10; omega⟩
def tag13 (h : Fin 6) : Fin (m donor) :=
  tailTicketEvaluation (show core donor+tails donor≤m donor by decide) (ntail h)

theorem paint13 (u : Fin 6) : paint donor (tag13 u)=0 := by fin_cases u <;> decide +kernel

theorem label13 (h : Fin 6) : (lab roster donor (tag13 h)).val=528+h.val := by
  change (roster ⟨donor,tag13 h⟩).val=528+h.val
  rw [roster_number]
  change 513+(15+h.val)=528+h.val
  omega

theorem htail13 (h : Fin 6) :
    address.tail (lab roster donor (tag13 h))=some (h.val+1) :=
  literal_tail_ticket_eval roster core tails paint donor (by decide) (ntail h)

theorem earlier13 (h : Fin 6) (l : Fin (m donor)) (n : ℕ) (V : Coords 15)
    (hr : tailRoleFrom roster address donor (tag13 h) l=.tail n V) (hn : n<h.val+1) :
    ∃ j : Fin h.val, l.val=15+j.val :=
  literal_tail_ticket_earlier roster core tails paint donor (by decide) (ntail h) l n V hr hn

theorem out13 (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (hE : ∀ j,outPart E j=fixed j)
    (j : Fin 14) (hj : j.val<10) : (outPart E j).val=15+j.val := by
  rw [hE]
  change (if j.val<10 then 15+j.val else j.val-10)=_
  rw [if_pos hj]

/-- Genuine fixed-frame combinations for the six consecutive owner-13
nested seats, with no second adjugate or seat-specific basis. -/
theorem actual_core13 (h : Fin 6)
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin 26) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next donor))) H)
    (E : Fin 26 ⊕ Fin 14 ≃ Fin 40) (hE : ∀ j,outPart E j=fixed j) (u : Fin (14-h.val)) :
    box (axis 0) (vecMul (coreMask 15 (donorFrame E (labels y (lab roster donor)*H) (survival13 h u)))
      (labels y (lab roster donor))) (z (lab roster donor (tag13 h))) ∈ sameRaw roster next address y z := by
  have hi : address.ink (lab roster donor (tag13 h)) = axis 0 := by
    change (withSplitAddress roster core tails paint).ink (roster ⟨donor,tag13 h⟩)=_
    rw [split_paint_at,paint13 h]
  rw [← hi]
  apply literal_fixed_core roster next address y z donor (tag13 h) H hH E (survival13 h u)
    (h.val+1) 15 (htail13 h)
  · intro l
    exact literal_tail_ticket_core_mask roster core tails paint donor (by decide) (ntail h) l
  · intro l n V hr hn
    obtain ⟨j,hj⟩ := earlier13 h l n V hr hn
    let q : Fin 14 := ⟨j.val,by have := j.isLt; omega⟩
    refine ⟨q,Fin.ext ?_,?_⟩
    · exact (out13 E hE q (by have := j.isLt; change j.val<10; omega)).trans hj.symm
    · intro he
      have hx := congrArg Fin.val he
      change j.val=h.val+u.val at hx
      omega

#print axioms actual_core13
end
end RectangularH3.SmallWide.Split164
