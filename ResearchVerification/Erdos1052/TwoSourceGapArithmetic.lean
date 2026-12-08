import Mathlib

namespace ResearchVerification.Erdos1052

/-- A multiplier-two step between nonzero residues modulo three forces
its bottom label to be one modulo three. -/
theorem unitStepModThree (p : ℕ) (hp : 3 ≤ p)
    (hp0 : p % 3 ≠ 0) (hq0 : (2 * p - 1) % 3 ≠ 0) :
    (p - 1) % 3 = 0 := by
  have hdiv := Nat.mod_add_div p 3
  have hmod : p % 3 < 3 := Nat.mod_lt p (by decide)
  have hcases : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hcases with h | h
  · have hsub : p - 1 = 3 * (p / 3) := by omega
    rw [hsub]
    simp
  · have hstep : 2 * p - 1 = 3 * (2 * (p / 3) + 1) := by omega
    have hz : (2 * p - 1) % 3 = 0 := by rw [hstep]; simp
    exact (hq0 hz).elim

/-- The sorted prefix budget grows at most geometrically. -/
theorem twoSourcePrefixBudget (C : ℕ) (s : ℕ → ℕ)
    (h0 : s 0 = 0) (hstep : ∀ j, s (j + 1) ≤ 2 * s j + C) :
    ∀ j, s j + C ≤ 2 ^ j * C := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    calc
      s (j + 1) + C ≤ 2 * (s j + C) := by
        have h := hstep j
        omega
      _ ≤ 2 * (2 ^ j * C) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (j + 1) * C := by rw [pow_succ]; ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.unitStepModThree
#print axioms ResearchVerification.Erdos1052.twoSourcePrefixBudget

namespace ResearchVerification.Erdos1052

/-- Residue form of the three-step obstruction. The hypotheses are the
reduced affine recurrences of a constant-multiplier unary block. -/
theorem threeStepResidue (b p q r s : ℕ)
    (hb : b < 3) (hp : p < 3) (hq : q < 3) (hr : r < 3) (hs : s < 3)
    (hb0 : b ≠ 0) (hq0 : q ≠ 0) (hr0 : r ≠ 0) (hs0 : s ≠ 0)
    (h₁ : (q + 1) % 3 = (b * p) % 3)
    (h₂ : (r + 1) % 3 = (b * q) % 3)
    (h₃ : (s + 1) % 3 = (b * r) % 3) : b = 2 ∧ p = 1 := by
  have hb' : b = 1 ∨ b = 2 := by omega
  rcases hb' with h | h
  · subst b
    simp only [one_mul] at h₁ h₂ h₃
    omega
  · subst b
    omega

/-- Prefix budget for general constant-multiplier blocks. -/
theorem threeSourcePrefixBudget (C : ℕ) (s : ℕ → ℕ)
    (h0 : s 0 = 0) (hstep : ∀ j, s (j + 1) ≤ 3 * s j + C) :
    ∀ j, 2 * s j + C ≤ 3 ^ j * C := by
  intro j
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    calc
      2 * s (j + 1) + C ≤ 3 * (2 * s j + C) := by
        have h := hstep j
        omega
      _ ≤ 3 * (3 ^ j * C) := Nat.mul_le_mul_left 3 ih
      _ = 3 ^ (j + 1) * C := by rw [pow_succ]; ring

end ResearchVerification.Erdos1052

#print axioms ResearchVerification.Erdos1052.threeStepResidue
#print axioms ResearchVerification.Erdos1052.threeSourcePrefixBudget
