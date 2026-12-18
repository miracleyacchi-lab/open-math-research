import SplitTicket159

namespace RectangularH3.SmallWide.Split158
open RectangularH3.Packet RectangularH3.SmallWide.Split153
noncomputable section

variable {a r : ℕ} {M : Fin a → ℕ}

/-- The coefficient chart is the same contiguous partition as the ticket
list, so the earlier restrictions occur literally in its first block. -/
def tailTicketSplit {q d : ℕ} (h : Fin q) (hh : h.val≤d) :
    Fin h.val ⊕ Fin (d-h.val) ≃ Fin d :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hh))

theorem tailTicketSplit_in {q d : ℕ} (h : Fin q) (hh : h.val≤d) (u : Fin h.val) :
    (inPart (tailTicketSplit h hh) u).val=u.val := rfl

theorem tailTicketSplit_alignment {i : Fin a} {w q s d : ℕ}
    (hw : w+q≤M i) (hd : d≤w) (h : Fin q) (hh : h.val≤d)
    (E : Fin s ⊕ Fin d ≃ Fin (M i))
    (hE : ∀ j, outPart E j=tailTicketPick hw hd h hh j) :
    let earlier : Fin h.val ↪ Fin (M i) :=
      segmentEmbedding (show w+h.val≤M i by have := h.isLt; omega)
    (earlier : Fin h.val → Fin (M i))=outPart E ∘ inPart (tailTicketSplit h hh) := by
  funext u
  apply Fin.ext
  change w+u.val=(outPart E (inPart (tailTicketSplit h hh) u)).val
  rw [hE,tailTicketPick_val,tailTicketSplit_in,if_pos u.isLt]

#print axioms tailTicketSplit_alignment
end
end RectangularH3.SmallWide.Split158

