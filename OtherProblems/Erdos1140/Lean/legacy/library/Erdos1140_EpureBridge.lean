import FormalConjectures.ErdosProblems.«1140»
import Mathlib

/-!
A source-faithful bridge from Erdős 1140 to Epure--Gică, Theorem 4.1.
This file proves the *reduction* only, not the external classification theorem.
The classification hypothesis is deliberately explicit: this is NOT a
complete proof of Erdos1140.erdos_1140.R1.H1.

Paper (Theorem 4.1): https://rms.unibuc.ro/bulletin/pdf/53-3/GicaEpure.pdf
The four numbers in the actual theorem are 10, 26, 122, 362.
-/

namespace Erdos1140EpureBridge

/-- The double-prime property for even nonnegative square arguments. -/
def EpureProperty (N : ℕ) : Prop :=
  ∀ a : ℕ, Even a → a ^ 2 ≤ N →
    ∃ q : ℕ, q.Prime ∧ N - a ^ 2 = 2 * q

/-- The Erdős property at `n` yields Epure's property at `N = 2*n`. -/
theorem to_epure (n : ℕ) (hmod4 : n % 4 = 1)
    (h : Erdos1140.Erdos1140Prop n) :
    EpureProperty (2 * n) := by
  intro a ha hle
  obtain ⟨x, rfl⟩ := ha
  have hsq : (x + x) ^ 2 = 2 * (2 * x ^ 2) := by ring
  rw [hsq] at hle ⊢
  have hx : 2 * x ^ 2 < n := by omega
  exact ⟨n - 2 * x ^ 2, h.2 x hx, by omega⟩

/-- The *external mathematical theorem* still requiring a Lean formalization. -/
def EpureClassification : Prop :=
  ∀ N : ℕ, N % 8 = 2 → EpureProperty N →
    N = 10 ∨ N = 26 ∨ N = 122 ∨ N = 362

/-- Assuming the published classification, no `n > 199` in the given
    congruence classes can satisfy the Erdős property. -/
theorem no_large_residue_of_classification
    (classification : EpureClassification)
    (n : ℕ) (hbig : 199 < n) (h : Erdos1140.Erdos1140Prop n)
    (hr : n % 60 = 1 ∨ n % 60 = 49) : False := by
  have hmod4 : n % 4 = 1 := by
    rcases hr with h1 | h2 <;> omega
  have hmod8 : (2 * n) % 8 = 2 := by omega
  have hclass := classification (2 * n) hmod8 (to_epure n hmod4 h)
  rcases hclass with h1 | h2 | h3 | h4 <;> omega

end Erdos1140EpureBridge
