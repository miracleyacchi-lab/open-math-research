import OfficialMixedD2Literal2342
import SecondDeficitExactP302342

namespace RectangularH3.Backwards107
open ShortPencil.Wide

def D2P32Candidates0005 (a b c : ℕ) : Prop :=
    (a,b,c)=(4,11,25) ∨ (a,b,c)=(4,25,66) ∨
    (a,b,c)=(4,27,72) ∨ (a,b,c)=(6,11,43)

private theorem add_p32_0005 {a b c : ℕ}
    (h : Strict a b c ∧ scopeAfterOddPencil2320 a b c ∧ Cap scopeAfterOddPencil2320 a b c)
    (hmix : ¬ mixedPencilActualHit2342 a b c)
    (hsingle : ¬ d2Literal458Hit2342 a b c) :
    Strict a b c ∧ scopeAfterMixedD2Literal2342 a b c ∧ Cap scopeAfterMixedD2Literal2342 a b c := by
  obtain ⟨hs,hp,hc⟩ := h
  have h31 : scopeAfterMixedThree2342 a b c := ⟨hp,hc,hmix⟩
  have hc31 : Cap scopeAfterMixedThree2342 a b c := fun hu hn => hc hu hn.1
  exact ⟨hs,⟨h31,hc31,hsingle⟩,fun hu hn => hc31 hu hn.1⟩

theorem d2_4_11_25_live_p32_0005 :
    Strict 4 11 25 ∧ scopeAfterMixedD2Literal2342 4 11 25 ∧
      Cap scopeAfterMixedD2Literal2342 4 11 25 := by
  apply add_p32_0005 d2_4_11_25_live_p30_2342
  · have hr : expected 4 11 25 = 29 := by decide +kernel
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,_,_,hm,_,_,_⟩ | ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ | ⟨_,_,ho,_⟩)
    · norm_num at hm
      omega
    · norm_num [L] at huA hu
      omega
    · norm_num at ho
  · unfold d2Literal458Hit2342
    decide +kernel
#print axioms d2_4_11_25_live_p32_0005

theorem d2_4_25_66_live_p32_0005 :
    Strict 4 25 66 ∧ scopeAfterMixedD2Literal2342 4 25 66 ∧
      Cap scopeAfterMixedD2Literal2342 4 25 66 := by
  apply add_p32_0005 d2_4_25_66_live_p30_2342
  · have hr : expected 4 25 66 = 71 := by decide +kernel
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,ho,_⟩ | ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ | ⟨_,_,ho,_⟩)
    · norm_num at ho
    · norm_num [L] at huA hu
      omega
    · norm_num at ho
  · unfold d2Literal458Hit2342
    decide +kernel
#print axioms d2_4_25_66_live_p32_0005

theorem d2_4_27_72_live_p32_0005 :
    Strict 4 27 72 ∧ scopeAfterMixedD2Literal2342 4 27 72 ∧
      Cap scopeAfterMixedD2Literal2342 4 27 72 := by
  apply add_p32_0005 d2_4_27_72_live_p30_2342
  · have hr : expected 4 27 72 = 77 := by decide +kernel
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,ho,_⟩ | ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ | ⟨_,_,ho,_⟩)
    · norm_num at ho
    · norm_num [L] at huA hu
      omega
    · norm_num at ho
  · unfold d2Literal458Hit2342
    decide +kernel
#print axioms d2_4_27_72_live_p32_0005

theorem d2_6_11_43_live_p32_0005 :
    Strict 6 11 43 ∧ scopeAfterMixedD2Literal2342 6 11 43 ∧
      Cap scopeAfterMixedD2Literal2342 6 11 43 := by
  apply add_p32_0005 d2_6_11_43_live_p30_2342
  · have hr : expected 6 11 43 = 49 := by decide +kernel
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,_,_,hm,_,_,_⟩ | ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ | ⟨_,_,ho,_⟩)
    · norm_num at hm
      omega
    · norm_num [L] at huA hu
      omega
    · norm_num at ho
  · unfold d2Literal458Hit2342
    decide +kernel
#print axioms d2_6_11_43_live_p32_0005

theorem p32_second_exact_four_0005 {a b c : ℕ} :
    (Strict a b c ∧ scopeAfterMixedD2Literal2342 a b c ∧ Cap scopeAfterMixedD2Literal2342 a b c ∧
      deficit a b c=L a b+2) ↔ D2P32Candidates0005 a b c := by
  constructor
  · rintro ⟨hs,hp,_,he⟩
    rcases p30_second_exact_five_2342.mp ⟨hs,hp.1.1,hp.1.2.1,he⟩ with h|h|h|h|h
    · exact (hp.2.2 h).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · unfold D2P32Candidates0005
    rintro (h|h|h|h) <;>
      rcases Prod.mk.inj h with ⟨rfl,hTail⟩ <;>
      rcases Prod.mk.inj hTail with ⟨rfl,rfl⟩

    · obtain ⟨hs,hp,hc⟩ := d2_4_11_25_live_p32_0005
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_25_66_live_p32_0005
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_4_27_72_live_p32_0005
      exact ⟨hs,hp,hc,by decide +kernel⟩
    · obtain ⟨hs,hp,hc⟩ := d2_6_11_43_live_p32_0005
      exact ⟨hs,hp,hc,by decide +kernel⟩
#print axioms p32_second_exact_four_0005
end RectangularH3.Backwards107
