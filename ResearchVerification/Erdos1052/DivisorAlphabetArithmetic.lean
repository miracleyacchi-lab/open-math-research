import Mathlib

namespace ResearchVerification

/-- A multiplier congruent to one gives a downward translation. -/
theorem divisorAlphabet_step (q m u v : ℤ) (hm : q ∣ m - 1)
    (hv : v = m * u - 1) : q ∣ v - u + 1 := by
  obtain ⟨k, hk⟩ := hm
  refine ⟨k * u, ?_⟩
  rw [hv]
  calc
    m * u - 1 - u + 1 = (m - 1) * u := by ring
    _ = q * (k * u) := by rw [hk]; ring

/-- Translation congruences accumulate without any equality of multipliers. -/
theorem divisorAlphabet_prefix (p : ℕ → ℤ) (q : ℤ) (n : ℕ)
    (h : ∀ i < n, q ∣ p (i + 1) - p i + 1) :
    q ∣ p n - p 0 + (n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha := ih (fun i hi => h i (by omega))
    have hb := h n (by omega)
    rw [Nat.cast_succ]
    have he : p (n + 1) - p 0 + ((n : ℤ) + 1) =
        (p n - p 0 + (n : ℤ)) + (p (n + 1) - p n + 1) := by ring
    rw [he]
    exact dvd_add ha hb

end ResearchVerification
