import OfficialD2FirstPressure0005
import MixedLatestLiteral2342

namespace RectangularH3.Backwards107

theorem live_of_mixed_not_literals_0027 {a b c : ℕ}
    (h : scopeAfterMixedThree2342 a b c ∧ Cap scopeAfterMixedThree2342 a b c)
    (h₁ : ¬ d2Literal458Hit2342 a b c) (h₂ : ¬ d2FirstPressureHit0005 a b c) :
    scopeAfterD2FirstPressure0005 a b c ∧ Cap scopeAfterD2FirstPressure0005 a b c := by
  have hp : scopeAfterMixedD2Literal2342 a b c := ⟨h.1,h.2,h₁⟩
  have hc : Cap scopeAfterMixedD2Literal2342 a b c := fun hu hn => h.2 hu hn.1
  exact ⟨⟨hp,hc,h₂⟩,fun hu hn => hc hu hn.1⟩

theorem band_live_p33_0027 :
    Strict 13 13 95 ∧ scopeAfterD2FirstPressure0005 13 13 95 ∧
      Cap scopeAfterD2FirstPressure0005 13 13 95 := by
  refine ⟨by constructor <;> decide,live_of_mixed_not_literals_0027
    band_still_live_mixed_three_2342 ?_ ?_⟩
  · unfold d2Literal458Hit2342
    decide +kernel
  · unfold d2FirstPressureHit0005
    decide +kernel

theorem g29_live_p33_0027 :
    Strict 25 47 75 ∧ scopeAfterD2FirstPressure0005 25 47 75 ∧
      Cap scopeAfterD2FirstPressure0005 25 47 75 := by
  refine ⟨by constructor <;> decide,live_of_mixed_not_literals_0027
    g29_still_live_mixed_three_2342 ?_ ?_⟩
  · unfold d2Literal458Hit2342
    decide +kernel
  · unfold d2FirstPressureHit0005
    decide +kernel

#print axioms band_live_p33_0027
#print axioms g29_live_p33_0027
end RectangularH3.Backwards107
