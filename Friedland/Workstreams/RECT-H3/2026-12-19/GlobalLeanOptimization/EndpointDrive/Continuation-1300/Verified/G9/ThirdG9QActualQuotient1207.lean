import ThirdG9NormalizedSliceTransport1034
import ThirdG9NormalizedConormal1034

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
noncomputable section

/-- The normalized Q slice is indexed by (old right, old left).
Pairing with its coefficients evaluates the original (old left, old right)
physical conormal; no permutation of owner or chronological labels is used. -/
theorem g9_q_transposed_foot_pairing1207 {a b c u : ℕ} {P Q : Fin c}
    {I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (w : G9PairRow0945 a b c P Q → ℂ) (hQ : Q ∈ ({P,Q} : Finset (Fin c)))
    (x : I → ℂ) (y : J → ℂ) :
    dotProduct y (Matrix.mulVec (Matrix.of (fun (j : J) (i : I) => w ⟨(σ (.inr i),τ (.inr j),Q),hQ⟩)) x) =
      g9PairSliceEval0945 w Q hQ (g9EmbedFoot1034 σ x) (g9EmbedFoot1034 τ y) := by
  classical
  unfold g9PairSliceEval0945
  rw [←g9_norm_product_eq1034, Fintype.sum_prod_type, Finset.sum_comm]
  rw [←σ.sum_comp, Fintype.sum_sum_type]
  simp [g9EmbedFoot1034]
  apply Finset.sum_congr rfl
  intro i _
  rw [←τ.sum_comp, Fintype.sum_sum_type]
  simp
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm (y j) (x i)]


theorem g9_q_transposed_quotient1207 {a b c u : ℕ} {P Q : Fin c}
    {I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (X : Fin u → Fin a → ℂ) (Y : Fin u → Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ) (hQ : Q ∈ ({P,Q} : Finset (Fin c)))
    (hL : ∀ i z, g9PairSliceEval0945 w Q hQ (X i) z=0)
    (hR : ∀ i z, g9PairSliceEval0945 w Q hQ z (Y i)=0)
    (hX : (g9OwnerHead1034 σ X).det≠0) (hY : (g9OwnerHead1034 τ Y).det≠0)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    let x' := g9OwnerTail0453 (g9OwnerHead1034 σ X) (g9OwnerFoot1034 σ X)
      (fun i => x (σ (.inl i))) (fun i => x (σ (.inr i)))
    let y' := g9OwnerTail0453 (g9OwnerHead1034 τ Y) (g9OwnerFoot1034 τ Y)
      (fun j => y (τ (.inl j))) (fun j => y (τ (.inr j)))
    dotProduct y' (Matrix.mulVec (Matrix.of (fun (j : J) (i : I) => w ⟨(σ (.inr i),τ (.inr j),Q),hQ⟩)) x') =
      (g9OwnerHead1034 σ X).det * (g9OwnerHead1034 τ Y).det *
      g9PairSliceEval0945 w Q hQ x y := by
  dsimp only
  rw [g9_q_transposed_foot_pairing1207]
  exact g9_literal_slice_quotient1034 σ τ X Y w Q hQ hL hR hX hY x y

end
end RectangularH3.ThirdG9
