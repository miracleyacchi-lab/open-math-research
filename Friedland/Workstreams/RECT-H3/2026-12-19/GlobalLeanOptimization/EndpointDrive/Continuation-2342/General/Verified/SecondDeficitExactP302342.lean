import SecondDeficitFinite2342
import D2Live4x5x82342
import D2Live4x11x252342
import D2Live4x25x662342
import D2Live4x27x722342
import D2Live6x11x432342

namespace RectangularH3.Backwards107

theorem p30_second_exact_five_2342 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterOddPencil2320 a b c ∧ Cap scopeAfterOddPencil2320 a b c ∧
      deficit a b c=L a b+2) ↔
    ((a,b,c)=(4,5,8) ∨ (a,b,c)=(4,11,25) ∨
      (a,b,c)=(4,25,66) ∨ (a,b,c)=(4,27,72) ∨ (a,b,c)=(6,11,43)) := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    exact p30_second_five_candidates_2342 hs hp he
  · rintro (h|h|h|h|h) <;>
      rcases Prod.mk.inj h with ⟨rfl,hTail⟩ <;>
      rcases Prod.mk.inj hTail with ⟨rfl,rfl⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_5_8_live_p30_2342
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_11_25_live_p30_2342
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_25_66_live_p30_2342
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_27_72_live_p30_2342
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_6_11_43_live_p30_2342
      exact ⟨hs,hp,hc,by decide +kernel⟩

#print axioms p30_second_exact_five_2342
end RectangularH3.Backwards107
