import SplitFixedPhysical161
import SplitPilotTicket160
import SplitPilotThird159

namespace RectangularH3.SmallWide.Split161.Pilot09
open RectangularH3.Packet RectangularH3.EarlyTransport46
open RectangularH3.SmallWide.Split153 RectangularH3.SmallWide.Split154
open RectangularH3.SmallWide.Split158 RectangularH3.SmallWide.Split158.Pilot
open RectangularH3.SmallWide.Split159.Pilot
open RectangularH3.SmallWide.Split160 RectangularH3.SmallWide.Split160.Pilot09
open RectangularH3.SmallWide.Split161
open Matrix
noncomputable section

def oneTail : Fin (tails donor) := ⟨1,by decide⟩

theorem one_earlier (l : Fin (m donor)) (n : ℕ) (V : Coords 15)
    (hr : tailRoleFrom roster address donor evalLabel l=.tail n V) (hn : n<2) :
    l=earlyLabel := by
  let hw : core donor+tails donor≤m donor := by decide
  have hr' : (withSplitAddress roster core tails paint).atTail
      (roster ⟨donor,tailTicketEvaluation hw oneTail⟩) (roster ⟨donor,l⟩)=.tail n V := hr
  obtain ⟨u,hu⟩ := literal_tail_ticket_earlier roster core tails paint donor hw oneTail l n V hr' hn
  have h0 : u.val=0 := by have := u.isLt; change u.val<1 at this; omega
  apply Fin.ext
  simpa [h0,earlyLabel,show core donor=15 by decide] using hu

/-- All 13 core combinations and the earlier unit in donor 13's
nested seat are actual tangent-limit rows. The same frame as in the
independence proof is used, with no per-row re-selection of pivots. -/
theorem pilot_actual_repair
    (y : ListOf 593 66) (z : ListOf 593 118)
    (H : Matrix (Fin 66) (Fin (66-m (next donor))) ℂ)
    (hH : QuotientSplit (labels y (lab roster (next donor))) H)
    (E : Fin (66-m (next donor)) ⊕ Fin 14 ≃ Fin (m donor))
    (hE : ∀ j, outPart E j = fixed j)
    (hdet : ((labels y (lab roster donor)*H).submatrix (inPart E) id).det ≠ 0) :
    (∀ j : Fin 13,
      box (axis 0) (vecMul (coreMask 15 (donorFrame E (labels y (lab roster donor)*H) (survivor j)))
        (labels y (lab roster donor))) (z (lab roster donor evalLabel)) ∈ sameRaw roster next address y z) ∧
    box (axis 0) (y (lab roster donor earlyLabel)) (z (lab roster donor evalLabel)) ∈
      sameRaw roster next address y z := by
  have he : outPart E (0:Fin 14)=earlyLabel := by rw [hE]; rfl
  have ht : address.tail (lab roster donor evalLabel)=some 2 := literal_paints.2.2
  constructor
  · intro j
    rw [← show address.ink (lab roster donor evalLabel) = axis 0 from literal_paints.1]
    apply literal_fixed_core roster next address y z donor evalLabel H hH E (survivor j) 2 15 ht
    · intro l
      exact literal_tail_ticket_core_mask roster core tails paint donor (by decide) oneTail l
    · intro l n V hr hn
      refine ⟨0,he.trans (one_earlier l n V hr hn).symm,?_⟩
      intro hn'
      have hf := congrArg Fin.val hn'
      change 0=j.val+1 at hf
      omega
  · rw [← he]
    apply literal_selected_earlier roster next address y z donor evalLabel H hH E 0 hdet 2 1 (axis 0) ht (by decide)
    · rw [he]
      exact literal_paints.2.1
    · intro l n V hr hn
      exact ⟨0,he.trans (one_earlier l n V hr (by omega)).symm⟩

#print axioms pilot_actual_repair
end
end RectangularH3.SmallWide.Split161.Pilot09
