import Mathlib

namespace ResearchVerification

theorem signedLeafGap_factor_identity (v : ℤ) :
    v^10 - v^5 + 1 =
      (v^2-v+1)*(v^8+v^7-v^5-v^4-v^3+v+1) := by
  ring

theorem signedLeafGap_factor_dvd (v : ℤ) :
    v^2-v+1 ∣ v^10-v^5+1 := by
  exact ⟨v^8+v^7-v^5-v^4-v^3+v+1, signedLeafGap_factor_identity v⟩

theorem signedLeafGap_upper_expansion (x y : ℚ) :
    (1+x+x^2/2)*(1-x+y)*(1-y) =
      1-x^2/2-x^3/2+y*(x+x^2+x^3/2)-y^2*(1+x+x^2/2) := by
  ring

end ResearchVerification
