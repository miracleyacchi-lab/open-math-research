import Mathlib

namespace ResearchVerification.Erdos1052

-- Arithmetic helpers only, not the compactness theorem or original H2.
theorem hankelRank_rankOne_prime_triple (p q r : ℕ)
    (hp : Nat.Prime p) (hn : ¬ p ∣ q) (he : p * r = q * q) : False := by
  have hd : p ∣ q * q := ⟨r, he.symm⟩
  exact hn ((hp.dvd_mul.mp hd).elim id id)

theorem hankelRank_affine_congr (m m' x x' c k : ℤ)
    (hm : k ∣ m - m') (hx : k ∣ x - x') :
    k ∣ (m*x-c)-(m'*x'-c) := by
  rcases hm with ⟨u,hu⟩
  rcases hx with ⟨v,hv⟩
  refine ⟨u*x + m'*v, ?_⟩
  calc
    (m*x-c)-(m'*x'-c) = (m-m')*x + m'*(x-x') := by ring
    _ = k*(u*x+m'*v) := by rw [hu,hv]; ring

theorem hankelRank_gap_arithmetic (T f F tail : ℚ)
    (h : F-f ≤ tail) (ht : tail ≤ (T-f)/2) : (T-f)/2 ≤ T-F := by
  linarith

#print axioms hankelRank_rankOne_prime_triple
#print axioms hankelRank_affine_congr
#print axioms hankelRank_gap_arithmetic

end ResearchVerification.Erdos1052
