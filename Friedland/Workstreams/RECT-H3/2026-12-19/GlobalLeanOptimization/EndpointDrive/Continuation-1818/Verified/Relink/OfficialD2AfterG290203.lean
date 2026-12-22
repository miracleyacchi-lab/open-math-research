import P36ExactD2AfterG290203
import GF5ShardF42566Grid

namespace RectangularH3.Backwards107

def fixedD242566Hit0203 (a b c : ℕ) : Prop := (a,b,c) = (4,25,66)

theorem valid_fixed_d2_42566_0203 : Valid fixedD242566Hit0203 := by
  intro a b c _ h
  unfold fixedD242566Hit0203 at h
  obtain ⟨ha,hbc⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hbc
  subst a
  subst b
  subst c
  exact Packed5.GF5ShardF42566.exact_grid

abbrev scopeAfterG29D2425660203 := afterHit scopeAfterG290203 fixedD242566Hit0203

theorem official_after_g29_and_d2_42566_0203 : H3Exact ↔ Ends scopeAfterG29D2425660203 :=
  official_after_fixed_g29_0203.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_fixed_d2_42566_0203)).trans all_iff_ends)

theorem p37_second_remaining_0203 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterG29D2425660203 a b c ∧ Cap scopeAfterG29D2425660203 a b c ∧
      deficit a b c = L a b+2) ↔ (a,b,c) = (4,27,72) := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    rcases p36_second_exact_two_0203.mp ⟨hs,hp.1,hp.2.1,he⟩ with h|h
    · exact (hp.2.2 h).elim
    · exact h
  · intro h
    have no42566 : ¬ fixedD242566Hit0203 a b c := by
      intro hf
      unfold fixedD242566Hit0203 at hf
      have hm := (Prod.mk.inj ((Prod.mk.inj (h.symm.trans hf)).2)).1
      omega
    obtain ⟨hs,hp,hc,he⟩ := p36_second_exact_two_0203.mpr (Or.inr h)
    exact ⟨hs,⟨hp,hc,no42566⟩,fun hu hn => hc hu hn.1,he⟩

#print axioms valid_fixed_d2_42566_0203
#print axioms official_after_g29_and_d2_42566_0203
#print axioms p37_second_remaining_0203
end RectangularH3.Backwards107
