import OfficialD2FirstPressure0005
import D2ExactP320005
import D2Grid6x11x43Split

namespace RectangularH3.Backwards107

theorem d2_6_11_43_live_after_first_pressure_0005 :
    Strict 6 11 43 ∧ scopeAfterD2FirstPressure0005 6 11 43 ∧
      Cap scopeAfterD2FirstPressure0005 6 11 43 := by
  obtain ⟨hs,hp,hc⟩ := d2_6_11_43_live_p32_0005
  have hp' : scopeAfterD2FirstPressure0005 6 11 43 :=
    ⟨hp,hc,by unfold d2FirstPressureHit0005; decide +kernel⟩
  exact ⟨hs,hp',fun hu hn => hc hu hn.1⟩

def d2SixElevenHit0005 (a b c : ℕ) : Prop := (a,b,c)=(6,11,43)
theorem valid_d2_six_eleven_0005 : Valid d2SixElevenHit0005 := by
  intro a b c _ h
  unfold d2SixElevenHit0005 at h
  obtain ⟨ha,htail⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj htail
  subst a
  subst b
  subst c
  exact Four.grid_6_11_43

abbrev scopeAfterD2SixEleven0005 :=
  afterHit scopeAfterD2FirstPressure0005 d2SixElevenHit0005

theorem official_after_d2_six_eleven_0005 :
    H3Exact ↔ Ends scopeAfterD2SixEleven0005 :=
  official_after_d2_first_pressure_0005.trans
    ((all_iff_ends.symm.trans (afterHit_iff valid_d2_six_eleven_0005)).trans all_iff_ends)

theorem d2_6_11_43_excluded_0005 :
    ¬ scopeAfterD2SixEleven0005 6 11 43 := fun h => h.2.2 rfl

#print axioms d2_6_11_43_live_after_first_pressure_0005
#print axioms official_after_d2_six_eleven_0005
#print axioms d2_6_11_43_excluded_0005
end RectangularH3.Backwards107
