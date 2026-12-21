import OfficialMixedD2Literal2342
import D2Live4x11x252342
import Odd5_4_11_25Grid

namespace RectangularH3.Backwards107
open ShortPencil.Wide

theorem d2_first_pressure_live_p32_0005 :
    Strict 4 11 25 ∧ scopeAfterMixedD2Literal2342 4 11 25 ∧
      Cap scopeAfterMixedD2Literal2342 4 11 25 := by
  obtain ⟨hs,hp,hc⟩ := d2_4_11_25_live_p30_2342
  have hm : ¬ mixedPencilActualHit2342 4 11 25 := by
    have hr : expected 4 11 25 = 29 := by decide +kernel
    unfold mixedPencilActualHit2342
    simp only [hr]
    rintro (⟨_,_,_,t,u,ht,_,_,hm,_,_,_⟩ |
      ⟨_,_,_,_,u,_,_,_,_,_,huA,hu⟩ |
      ⟨_,_,ho,_⟩)
    · norm_num at hm
      omega
    · norm_num [L] at huA hu
      omega
    · norm_num at ho
  have h31 : scopeAfterMixedThree2342 4 11 25 := ⟨hp,hc,hm⟩
  have hc31 : Cap scopeAfterMixedThree2342 4 11 25 := fun hu hn => hc hu hn.1
  have hsingle : ¬ d2Literal458Hit2342 4 11 25 := by
    unfold d2Literal458Hit2342
    decide +kernel
  exact ⟨hs,⟨h31,hc31,hsingle⟩,fun hu hn => hc31 hu hn.1⟩

def d2FirstPressureHit0005 (a b c : ℕ) : Prop := (a,b,c)=(4,11,25)
theorem valid_d2_first_pressure_0005 : Valid d2FirstPressureHit0005 := by
  intro a b c _ h
  unfold d2FirstPressureHit0005 at h
  obtain ⟨ha,htail⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj htail
  subst a
  subst b
  subst c
  exact Packed5.Odd5_4_11_25.grid

abbrev scopeAfterD2FirstPressure0005 :=
  afterHit scopeAfterMixedD2Literal2342 d2FirstPressureHit0005

theorem official_after_d2_first_pressure_0005 :
    H3Exact ↔ Ends scopeAfterD2FirstPressure0005 :=
  official_after_mixed_d2_literal_2342.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_d2_first_pressure_0005)).trans all_iff_ends)

theorem d2_first_pressure_excluded_0005 :
    ¬ scopeAfterD2FirstPressure0005 4 11 25 := fun h => h.2.2 rfl

#print axioms d2_first_pressure_live_p32_0005
#print axioms valid_d2_first_pressure_0005
#print axioms official_after_d2_first_pressure_0005
#print axioms d2_first_pressure_excluded_0005
end RectangularH3.Backwards107
