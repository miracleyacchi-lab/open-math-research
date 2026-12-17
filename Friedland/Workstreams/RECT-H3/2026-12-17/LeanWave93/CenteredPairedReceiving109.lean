import CenteredTightSlots108

namespace RectangularH3.Centered.AmbientCharge
open Matrix
open scoped BigOperators
noncomputable section
variable {a : ℕ} {K E : Fin a → ℕ}

/-- Apply the paired-slot saturation forced by the CENTERED arithmetic
to the supported products of the two literal incoming donor lists. -/
theorem receiving_top_of_tight_pairs109
    (R : Submodule ℂ (Slots K E → ℂ))
    (Z : ∀ g, Matrix (Fin (E g)) (Fin (E g)) ℂ)
    (p q : ∀ g, Fin (E g) → ℕ)
    (Y₁ : ∀ g h, Matrix (Fin (p g h)) (Fin (K g)) ℂ)
    (Y₂ : ∀ g h, Matrix (Fin (q g h)) (Fin (K g)) ℂ)
    (hz : ∀ g, Function.Surjective (fun u => vecMul u (Z g)))
    (cap : ∀ g h, p g h+q g h ≤ K g)
    (total : ∀ g, E g*K g ≤ ∑ h, (p g h+q g h))
    (rank : ∀ g h, Function.Surjective (Packet.stackRows (Y₁ g h) (Y₂ g h)).mulVec)
    (h₁ : ∀ g h j, receivingProduct g (Y₁ g h j) (Z g h) ∈ R)
    (h₂ : ∀ g h j, receivingProduct g (Y₂ g h j) (Z g h) ∈ R) :
    R = ⊤ := by
  classical
  let Y (g : Fin a) (h : Fin (E g)) :
      Matrix (Fin (p g h + q g h)) (Fin (K g)) ℂ :=
    (Packet.stackRows (Y₁ g h) (Y₂ g h)).submatrix finSumFinEquiv.symm id
  refine receiving_top_of_physical_slots R Z (fun g h => p g h + q g h) Y hz ?_ ?_
  · intro g h v
    have he := paired_exact_load108 (p g) (q g) (K g) (cap g)
      (by simpa only [Fintype.card_fin] using total g) h
    have hs := stacked_rows_span_of_tight108 (Y₁ g h) (Y₂ g h) he (rank g h)
    obtain ⟨u,hu⟩ := hs v
    refine ⟨u ∘ finSumFinEquiv.symm, ?_⟩
    funext j
    change (∑ i, u (finSumFinEquiv.symm i) *
      (Packet.stackRows (Y₁ g h) (Y₂ g h)) (finSumFinEquiv.symm i) j) = v j
    rw [←finSumFinEquiv.sum_comp]
    simpa only [Equiv.symm_apply_apply,vecMul_apply_eq_sum] using congrFun hu j
  · intro g h j
    dsimp only [Y]
    change receivingProduct g
      (fun k => (Packet.stackRows (Y₁ g h) (Y₂ g h)) (finSumFinEquiv.symm j) k)
      (Z g h) ∈ R
    cases hh : finSumFinEquiv.symm j with
    | inl i => exact h₁ g h i
    | inr i => exact h₂ g h i

#print axioms receiving_top_of_tight_pairs109
end
end RectangularH3.Centered.AmbientCharge
