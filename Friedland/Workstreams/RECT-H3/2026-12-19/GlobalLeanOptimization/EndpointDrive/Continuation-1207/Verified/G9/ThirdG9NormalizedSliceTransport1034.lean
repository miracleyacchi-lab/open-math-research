import ThirdG9NormalizedOwnerTransport1034

namespace RectangularH3.ThirdG9
open Matrix
noncomputable section

private def g9SliceW1034 {a b c : ℕ} {P Q : Fin c} (w : G9PairRow0945 a b c P Q → ℂ)
    (k : Fin c) (hk : k ∈ ({P,Q} : Finset (Fin c))) : Matrix (Fin a) (Fin b) ℂ :=
  fun i j => w ⟨(i,j,k),hk⟩

private theorem g9_slice_as_dot1034 {a b c : ℕ} {P Q : Fin c}
    (w : G9PairRow0945 a b c P Q → ℂ) (k : Fin c) (hk : k ∈ ({P,Q} : Finset (Fin c)))
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    g9PairSliceEval0945 w k hk x y = dotProduct x ((g9SliceW1034 w k hk).mulVec y) := by
  unfold g9PairSliceEval0945 dotProduct Matrix.mulVec
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Fin b, x i * y j * w ⟨(i,j,k),hk⟩) =
    x i * (∑ j : Fin b, w ⟨(i,j,k),hk⟩ * y j)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- On a literal pair conormal, passing both factors to the exact owner
quotient scales the original slice equation by the two determinant factors.
Both owner families are the actual ones; this lemma applies even when the
raw guard point does not put the owners at coordinate unit vectors. -/
theorem g9_literal_slice_quotient1034 {a b c u : ℕ} {P Q : Fin c} {I J : Type*}
    (σ : Fin u ⊕ I ≃ Fin a) (τ : Fin u ⊕ J ≃ Fin b)
    (X : Fin u → Fin a → ℂ) (Y : Fin u → Fin b → ℂ)
    (w : G9PairRow0945 a b c P Q → ℂ) (k : Fin c) (hk : k ∈ ({P,Q} : Finset (Fin c)))
    (hL : ∀ i z, g9PairSliceEval0945 w k hk (X i) z=0)
    (hR : ∀ i z, g9PairSliceEval0945 w k hk z (Y i)=0)
    (hX : (g9OwnerHead1034 σ X).det≠0) (hY : (g9OwnerHead1034 τ Y).det≠0)
    (x : Fin a → ℂ) (y : Fin b → ℂ) :
    let x' := g9EmbedFoot1034 σ
      (g9OwnerTail0453 (g9OwnerHead1034 σ X) (g9OwnerFoot1034 σ X)
        (fun i => x (σ (.inl i))) (fun i => x (σ (.inr i))))
    let y' := g9EmbedFoot1034 τ
      (g9OwnerTail0453 (g9OwnerHead1034 τ Y) (g9OwnerFoot1034 τ Y)
        (fun j => y (τ (.inl j))) (fun j => y (τ (.inr j))))
    g9PairSliceEval0945 w k hk x' y' =
      (g9OwnerHead1034 σ X).det * (g9OwnerHead1034 τ Y).det *
      g9PairSliceEval0945 w k hk x y := by
  dsimp only
  let M := g9SliceW1034 w k hk
  let ψ (y : Fin b → ℂ) : (Fin a → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => dotProduct x (M.mulVec y)
      map_add' := fun _ _ => add_dotProduct _ _ _
      map_smul' := fun _ _ => smul_dotProduct _ _ _ }
  let φ (x : Fin a → ℂ) : (Fin b → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun y => dotProduct (M.vecMul x) y
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hψ (x y) : ψ y x=g9PairSliceEval0945 w k hk x y :=
    (g9_slice_as_dot1034 w k hk x y).symm
  have hφ (x y) : φ x y=g9PairSliceEval0945 w k hk x y := by
    rw [g9_slice_as_dot1034,Matrix.dotProduct_mulVec]
    rfl
  have hl (z) := g9_owner_annihilator_reads_tail1034 σ X x (ψ z)
    (fun i => (hψ _ _).trans (hL i z)) hX
  have hr := g9_owner_annihilator_reads_tail1034 τ Y y (φ x)
    (fun i => (hφ _ _).trans (hR i x)) hY
  simp only [hψ] at hl
  simp only [hφ] at hr
  rw [hl,hr,mul_assoc]

#print axioms g9_literal_slice_quotient1034
end
end RectangularH3.ThirdG9
