import ThirdG9NormalizedSliceTransport1034
import ThirdG9NormalizedConormal1034

namespace RectangularH3.ThirdG9
open Matrix
open scoped BigOperators
noncomputable section

/-- The P quotient evaluates the original two-factor physical conormal
on the same actual coordinates and owner marks. -/
theorem g9_p_foot_pairing1300 {a b c u : ℕ} {P Q : Fin c}
    {I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (w : G9PairRow0945 a b c P Q → ℂ) (hP : P ∈ ({P,Q} : Finset (Fin c)))
    (x : I → ℂ) (y : J → ℂ) :
    dotProduct x (Matrix.mulVec (Matrix.of (fun (i : I) (j : J) => w ⟨(σ (.inr i),τ (.inr j),P),hP⟩)) y) =
      g9PairSliceEval0945 w P hP (g9EmbedFoot1034 σ x) (g9EmbedFoot1034 τ y) := by
  classical
  unfold g9PairSliceEval0945
  rw [←g9_norm_product_eq1034, Fintype.sum_prod_type]
  rw [←σ.sum_comp, Fintype.sum_sum_type]
  simp [g9EmbedFoot1034]
  apply Finset.sum_congr rfl
  intro i _
  rw [←τ.sum_comp, Fintype.sum_sum_type]
  simp


theorem g9_p_quotient1300 {a b c u : ℕ} {P Q : Fin c}
    {I J : Type*} [Fintype I] [Fintype J]
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (X : Fin u → Fin a → ℂ) (Y : Fin u → Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ) (hP : P ∈ ({P,Q} : Finset (Fin c)))
    (hL : ∀ i z, g9PairSliceEval0945 w P hP (X i) z=0)
    (hR : ∀ i z, g9PairSliceEval0945 w P hP z (Y i)=0)
    (hX : (g9OwnerHead1034 σ X).det≠0) (hY : (g9OwnerHead1034 τ Y).det≠0)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    let x' := g9OwnerTail0453 (g9OwnerHead1034 σ X) (g9OwnerFoot1034 σ X)
      (fun i => x (σ (.inl i))) (fun i => x (σ (.inr i)))
    let y' := g9OwnerTail0453 (g9OwnerHead1034 τ Y) (g9OwnerFoot1034 τ Y)
      (fun j => y (τ (.inl j))) (fun j => y (τ (.inr j)))
    dotProduct x' (Matrix.mulVec (Matrix.of (fun (i : I) (j : J) => w ⟨(σ (.inr i),τ (.inr j),P),hP⟩)) y') =
      (g9OwnerHead1034 σ X).det * (g9OwnerHead1034 τ Y).det *
      g9PairSliceEval0945 w P hP x y := by
  dsimp only
  rw [g9_p_foot_pairing1300]
  exact g9_literal_slice_quotient1034 σ τ X Y w P hP hL hR hX hY x y

end
end RectangularH3.ThirdG9
