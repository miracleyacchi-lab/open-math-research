import FourPencilExact0933
import FourSpareExact0933

namespace RectangularH3.Backwards107
open ShortPencil.Wide

/-- Exact old Pencil/Spare coverage at the genuine four-axis rank top:
the band uses the literal parity, and the alternate owner is not lost. -/
theorem four_old_gate_exact0933 {b c d q : ℕ}
    (hs : Strict 4 b c) (hd : 2≤d) (hdb : d+3≤b)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c))
    (he : deficit 4 b c=2*b-d) (hr : expected 4 b c=2*b+d)
    (hc : c=b+2+d+q) :
    (allPencilSpareHit0243 4 b c ∨ oddPencilActualHit2320 4 b c) ↔
      (deficit 4 b c%4=0 ∨ (b≤2*d+6 ∧ d+3*q+6+c%2≤b)) := by
  have hS := four_spare_divisor_iff0933 hs hd hdb htop he hr hc
  constructor
  · intro h
    rcases h with h|h
    · rcases h with h|h
      · exact .inr (four_pencil_necessary_band0933 hs (by omega) hdb hr hc (.inl h))
      · exact .inl (hS.mp h)
    · exact .inr (four_pencil_necessary_band0933 hs (by omega) hdb hr hc (.inr h))
  · rintro (h|⟨hb,hq⟩)
    · exact .inl (.inr (hS.mpr h))
    · exact four_pencil_rank_band_old_hits0812 hs hr hc hb hq

#print axioms four_old_gate_exact0933
end RectangularH3.Backwards107
