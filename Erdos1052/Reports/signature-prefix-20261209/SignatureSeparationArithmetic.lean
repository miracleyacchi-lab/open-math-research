import Mathlib

namespace ResearchVerification

theorem packet_signature_eq_of_close
    {T T' f f' D eps u : ℚ}
    (he : eps = D / 32) (huD : 256 * u ≤ D)
    (hTf : 0 ≤ T-f) (hTf' : T-f < 3*eps)
    (hT'f' : 0 ≤ T'-f') (hT'f'' : T'-f' < 3*eps)
    (hff : |f-f'| ≤ 12*u)
    (hsep : T ≠ T' → D ≤ |T-T'|) : T = T' := by
  by_contra hne
  have hs := hsep hne
  rcases abs_le.mp hff with ⟨hflo, hfhi⟩
  rcases le_total T T' with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
    linarith

#print axioms packet_signature_eq_of_close

end ResearchVerification
