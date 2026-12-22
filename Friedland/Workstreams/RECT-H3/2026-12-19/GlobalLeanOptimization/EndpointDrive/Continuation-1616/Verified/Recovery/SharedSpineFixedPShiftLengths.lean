import SharedSpineFixedPActualPencil
import Mathlib.LinearAlgebra.Pi

namespace RectangularH3.SharedSpine
open Module
variable {K D : Type} [Field K] [Fintype D] [DecidableEq D] [Nonempty D]

/-- Realize the original core count by literal rectangular blocks, using
up exactly b₀ coordinates and every block length at least t. -/
theorem fixedP_literal_lengths_and_core (b₀ t : ℕ) (ht : 0 < t)
    (h : Fintype.card D * t ≤ b₀) :
    ∃ n : D → ℕ, (∀ g, t ≤ n g+1) ∧
      Nonempty ((Fin b₀ → K) ≃ₗ[K] BatchCoreInput K n) := by
  classical
  let g₀ := Classical.choice (inferInstance : Nonempty D)
  let R := b₀-Fintype.card D*t
  let n (g : D) := (t-1) + if g=g₀ then R else 0
  have hn (g : D) : n g+1 = t + if g=g₀ then R else 0 := by
    unfold n
    omega
  have hc : Fintype.card (Σ g, Fin (n g+1)) = b₀ := by
    simp only [Fintype.card_sigma, Fintype.card_fin, hn, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change Fintype.card D*t + (b₀-Fintype.card D*t) = b₀
    omega
  let e : Fin b₀ ≃ (Σ g, Fin (n g+1)) := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hc])
  refine ⟨n,fun g => by rw [hn]; exact Nat.le_add_right _ _,?_⟩
  exact ⟨(LinearEquiv.piCongrLeft K (fun _ : Σ g, Fin (n g+1) => K) e).trans
    (LinearEquiv.piCurry K (fun _ _ => K))⟩

#print axioms fixedP_literal_lengths_and_core
end RectangularH3.SharedSpine
